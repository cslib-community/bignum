/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

import Batteries.Data.Nat
import Bignum.BitVec

public import Bignum.Memory.Basic

@[expose] public section

/-! # Lemmas about memory operations -/

namespace Bignum

/-! ## Byte list -/

namespace ByteList

theorem toNatLE_nil : ByteList.toNatLE [] = 0 := by
  rfl

theorem toNatLE_cons (b : BitVec 8) (bs : ByteList) :
    ByteList.toNatLE (b :: bs) = b.toNat + bs.toNatLE * 256 := by
  rw [toNatLE, bs.foldr_cons, ← toNatLE, Nat.shiftLeft_eq]

theorem headD_zero (bs : ByteList) :
    bs.headD 0#8 = .ofNat 8 (bs.toNatLE % 256) := by
  cases bs <;> simp [toNatLE_nil, show 256 = 2^8 from rfl,
    toNatLE_cons, BitVec.toNat_mod_cancel _]

theorem toNatLE_tail (bs : ByteList) :
    ByteList.toNatLE bs.tail = bs.toNatLE / 256 := by
  cases bs with
  | nil => simp [toNatLE_nil]
  | cons b _ => simp [toNatLE_cons,
      Nat.add_mul_div_right _ _ (Nat.zero_lt_succ _), b.isLt]

theorem toNatLE_take (k : Nat) (bs : ByteList) :
    ByteList.toNatLE (bs.take k) = bs.toNatLE % 2^(8 * k) := by
  induction k generalizing bs with
  | zero => simp [toNatLE_nil, Nat.mod_one]
  | succ k ih =>
    cases bs with
    | nil => simp [toNatLE_nil]
    | cons b _ =>
      have h : 2^(8 * k) * 256 = 2^(8 * (k + 1)) := by
        rw [Nat.mul_add, Nat.pow_add]
      simp [toNatLE_cons, ih, ← Nat.mul_mod_mul_right,
        h, b.toNat_add_mod_shift]

theorem toNatLE_append (bs₁ bs₂ : ByteList) :
    ByteList.toNatLE (bs₁ ++ bs₂) =
    bs₁.toNatLE + bs₂.toNatLE * 2^(8 * bs₁.length) := by
  induction bs₁ generalizing bs₂ with
  | nil => simp [toNatLE_nil]
  | cons _ _ ih => simp [List.cons_append, toNatLE_cons, Nat.add_assoc,
      ih, Nat.add_mul, Nat.mul_add, Nat.pow_add, Nat.mul_assoc]

theorem toNatLE_lt (bs : ByteList) : bs.toNatLE < 256^bs.length := by
  unfold toNatLE; conv => lhs; arg 1; intro _ _; rw [Nat.shiftLeft_eq]; simp
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [bs.foldr_cons, bs.length_cons, Nat.pow_add_one (m:=bs.length),
      Nat.mul_comm _ 256, Nat.mul_comm _ 256]
    have _ := b.toNat_lt_twoPow_length
    apply Nat.add_mul_lt_mul_of_lt_of_lt <;> assumption

theorem ofNatLE_zero (n : Nat) : ByteList.ofNatLE 0 n = [] := by
  rfl

theorem ofNatLE_succ (k n : Nat) :
    ByteList.ofNatLE k.succ n =
    BitVec.ofNat 8 n :: ByteList.ofNatLE k (n / 256) := by
  rw [ofNatLE]; congr; apply Nat.shiftRight_eq_div_pow

theorem length_ofNatLE (k n : Nat) : (ofNatLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ _ ih => rw [ofNatLE, List.length_cons, ih]

theorem length_ofIntLE (k : Nat) (n : Int) : (ofIntLE k n).length = k := by
  rw [ofIntLE, length_ofNatLE]

theorem ofNatLE_toNatLE (bs : ByteList) :
    .ofNatLE bs.length bs.toNatLE = bs := by
  induction bs with
  | nil => simp [ofNatLE]
  | cons b bs ih =>
    rw [bs.length_cons, ofNatLE_succ, toNatLE_cons]
    simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofNat_mul, BitVec.reduceOfNat, BitVec.mul_zero,
      BitVec.add_zero, List.cons.injEq, true_and]
    rw [Nat.add_div (by decide), BitVec.toNat_mod_cancel]
    simp only [Nat.zero_lt_succ, Nat.mul_div_left, Nat.mul_mod_left,
      Nat.add_zero]
    have h : b.toNat / 256 = 0 ∧ (if 256 ≤ b.toNat then 1 else 0) = 0 := by
      and_intros <;> simp only [Nat.div_eq_zero_iff, reduceCtorEq, false_or,
        ite_eq_right_iff, Nat.succ_ne_self, imp_false, Nat.not_le] <;>
        rw [show 256 = 2^8 from rfl] <;>
        apply b.toNat_lt_twoPow_of_le <;> simp
    simp [h, ih]

theorem toNatLE_ofNatLE_zero (k : Nat) :
    ByteList.toNatLE (.ofNatLE k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [ofNatLE_succ, toNatLE_cons, ih]

theorem toNatLE_ofNatLE (k n : Nat) :
    ByteList.toNatLE (.ofNatLE k n) = n % 256^k := by
  induction k generalizing n with
  | zero => rw [ofNatLE_zero, toNatLE_nil, Nat.mod_one]
  | succ _ ih => simp [ofNatLE_succ, toNatLE_cons, ih,
      Nat.mul_comm, ← Nat.mod_mul, Nat.pow_succ]

theorem ofNatLE_mod_cancel (k n : Nat) :
    ByteList.ofNatLE k (n % 256^k) = ByteList.ofNatLE k n := by
  conv => lhs; arg 1; rw [← length_ofNatLE k n]
  rw [← toNatLE_ofNatLE, ofNatLE_toNatLE]

theorem toNatLE_ofNatLE_of_lt (k n : Nat) (h : n < 256^k) :
    ByteList.toNatLE (.ofNatLE k n) = n := by
  simp [toNatLE_ofNatLE, Nat.mod_eq_iff_lt, h]

theorem ofIntLE_ofNat (k : Nat) (n : Nat) :
    ByteList.ofIntLE k (.ofNat n) = .ofNatLE k n := by
  rw [ofIntLE, Int.natAbs_emod_of_nonneg] <;> try lia
  apply ofNatLE_mod_cancel

theorem toBitVecLE_nil : ByteList.toBitVecLE [] = 0#0 := by
  rfl

theorem toBitVecLE_cons (b : BitVec 8) (bs : ByteList) :
    ByteList.toBitVecLE (b :: bs) = (bs.toBitVecLE ++ b).cast (
      by rw [List.length_cons, Nat.add_mul]) := by
  rw [toBitVecLE]

theorem ofBitVecLE_zero {w : Nat} (bv : BitVec w) :
    ByteList.ofBitVecLE 0 bv = [] := by
  rfl

theorem ofBitVecLE_succ (k : Nat) {w : Nat} (bv : BitVec w) :
    ByteList.ofBitVecLE k.succ bv =
    bv.extractLsb' 0 8 :: ofBitVecLE k (bv.extractLsb' 8 w) := by
  rfl

theorem length_ofBitVecLE (k : Nat) {w : Nat} (bv : BitVec w) :
    (ofBitVecLE k bv).length = k := by
  induction k generalizing w bv with
  | zero => rfl
  | succ _ ih => rw [ofBitVecLE, List.length_cons, ih]

theorem toBitVecLE_toNat (bs : ByteList) :
    bs.toBitVecLE.toNat = bs.toNatLE := by
  induction bs with
  | nil => simp [toBitVecLE_nil, toNatLE_nil]
  | cons b bs ih =>
    simp only [List.length_cons, toBitVecLE_cons, BitVec.toNat_cast,
      BitVec.toNat_append, ih, toNatLE_cons,
      ← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt_twoPow_length]
    rw [Nat.shiftLeft_eq, Nat.add_comm]

theorem ofNatLE_toNat (k : Nat) {w : Nat} (bv : BitVec w) :
    ByteList.ofNatLE k bv.toNat = ByteList.ofBitVecLE k bv := by
  induction k generalizing w bv with
  | zero => rfl
  | succ k ih =>
    rw [ofNatLE_succ, ofBitVecLE_succ, ← ih]; congr
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bv.isLt)]

theorem ofBitVecLE_toBitVecLE (bs : ByteList) :
    .ofBitVecLE bs.length bs.toBitVecLE = bs := by
  rw [← ofNatLE_toNat, toBitVecLE_toNat, ofNatLE_toNatLE]

theorem ofBitVecLE_toBitVecLE_of_length_eq (bs : ByteList) {k n : Nat}
    (hk : bs.length = k) (hn : bs.length * 8 = n) :
    .ofBitVecLE k (bs.toBitVecLE.cast hn) = bs := by
  subst hk hn; exact ofBitVecLE_toBitVecLE bs

theorem toBitVecLE_ofBitVecLE (k : Nat) {w : Nat} (bv : BitVec w) :
    ByteList.toBitVecLE (.ofBitVecLE k bv) = (bv.setWidth (k * 8)).cast (by
      rw [length_ofBitVecLE]) := by
  apply BitVec.eq_of_toNat_eq
  rw [toBitVecLE_toNat, BitVec.toNat_cast, BitVec.toNat_setWidth,
    ← ofNatLE_toNat, toNatLE_ofNatLE, Nat.mul_comm, Nat.pow_mul]

theorem ofBitVecLE_inj {k w : Nat} (bv₁ : BitVec (k * 8)) (bv₂ : BitVec w)
    (hw : k * 8 = w) :
    ByteList.ofBitVecLE k bv₁ = ByteList.ofBitVecLE k bv₂ →
    bv₁ = bv₂.cast hw.symm := by
  subst w; intro h; apply BitVec.eq_of_toNat_eq
  simpa [toBitVecLE_ofBitVecLE] using congrArg (·.toBitVecLE.toNat) h

theorem popNatLE_eq_none_iff (bs : ByteList) (n : Nat) :
    ByteList.popNatLE bs n = none ↔ n > bs.length := by
  grind [popNatLE, popLE_eq_none_iff]

theorem popNatLE_eq_some_iff (bs bs' : ByteList) (n n' : Nat) :
    ByteList.popNatLE bs n = some (n', bs') ↔
    n ≤ bs.length ∧ ByteList.toNatLE (bs.take n) = n' ∧ bs.drop n = bs' := by
  grind [popNatLE, popLE_eq_none_iff, popLE_eq_some_iff]

theorem popBitVecLE_eq_none_iff (bs : ByteList) (n : Nat) :
    ByteList.popBitVecLE bs n = none ↔ n > bs.length := by
  grind [popBitVecLE, popLE_eq_none_iff]

theorem popBitVecLE_eq_some_iff
    (bs bs' : ByteList) (n : Nat) (bv : BitVec (8 * n)) :
    ByteList.popBitVecLE bs n = some (bv, bs') ↔
    ∃ _ : n ≤ bs.length, ByteList.toBitVecLE (bs.take n) = bv.cast (by
      rw [List.length_take, Nat.min_eq_left, Nat.mul_comm]; assumption) ∧
    bs.drop n = bs' := by
  grind [popBitVecLE, popLE_eq_none_iff, popLE_eq_some_iff]

end ByteList

/-! ## Memory -/

namespace Memory

variable {w : Nat} (mem : Memory w) (addr : Address w)

/-! ### readBytesLE -/

theorem readBytesLE_zero : mem.readBytesLE addr 0 = [] := by
  rw [readBytesLE]

theorem readBytesLE_succ (k : Nat) :
    mem.readBytesLE addr (k + 1) =
    mem addr :: mem.readBytesLE (addr + 1#w) k := by
  rw [readBytesLE]

theorem readBytesLE_succ' (k : Nat) :
    mem.readBytesLE addr (k + 1) =
    mem.readBytesLE addr 1 ++ mem.readBytesLE (addr + 1#w) k := by
  rw [readBytesLE_succ]; congr

theorem readBytesLE_add (k₁ k₂ : Nat) :
    mem.readBytesLE addr (k₁ + k₂) =
    mem.readBytesLE addr k₁ ++ mem.readBytesLE (addr + .ofNat w k₁) k₂ := by
  induction k₁ generalizing addr k₂ with
  | zero => simp [readBytesLE_zero]
  | succ k₁ ih =>
    rw [Nat.add_comm, ← Nat.add_assoc]
    simp only [Nat.add_comm, readBytesLE_succ, List.cons_append,
      List.cons.injEq, true_and]
    have h : addr + BitVec.ofNat w (k₁ + 1) = addr + 1#w + .ofNat w k₁ := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm _ 1#w]
    rw [h, ← ih]

theorem readBytesLE_length_append (bs₁ bs₂ : ByteList) :
    mem.readBytesLE addr (bs₁ ++ bs₂).length =
    (mem.readBytesLE addr bs₁.length) ++
    mem.readBytesLE (addr + .ofNat w bs₁.length) bs₂.length := by
  induction bs₁ generalizing mem addr bs₂ with
  | nil => simp [readBytesLE_zero]
  | cons _ _ ih =>
    simp only [List.cons_append, List.length_cons]
    rw [readBytesLE_succ, ih, BitVec.add_assoc, BitVec.add_comm 1#w,
      BitVec.ofNat_add_ofNat, ← List.cons_append, ← readBytesLE_succ]

theorem readBytesLE_length_append_eq_append_iff (bs₁ bs₂ : ByteList) :
    mem.readBytesLE addr (bs₁ ++ bs₂).length = bs₁ ++ bs₂ ↔
    mem.readBytesLE addr bs₁.length = bs₁ ∧
    mem.readBytesLE (addr + .ofNat w bs₁.length) bs₂.length = bs₂ := by
  rw [readBytesLE_length_append]
  constructor
  · induction bs₁ generalizing mem addr bs₂ with
    | nil => simp [readBytesLE_zero]
    | cons _ bs₁' ih =>
      simp only [List.length_cons, readBytesLE_succ,
        List.cons_append, List.cons.injEq, and_imp]
      intro hb; simp only [hb, true_and, ← BitVec.ofNat_add_ofNat,
        BitVec.add_comm (.ofNat _ bs₁'.length), ← BitVec.add_assoc]
      intro h; apply ih _ _ _ h
  · intro ⟨_, _⟩; congr

theorem length_readBytesLE (k : Nat) :
    (mem.readBytesLE addr k).length = k := by
  induction k generalizing addr with
  | zero => rw [readBytesLE_zero, List.length_nil]
  | succ _ ih => rw [readBytesLE_succ, List.length_cons, ih]

theorem readBytesNatLE_zero :
    mem.readBytesNatLE addr 0 = 0 := by
  rw [readBytesNatLE]

theorem readBytesNatLE_succ (k : Nat) :
    mem.readBytesNatLE addr (k + 1) =
    mem.readBytesNatLE addr k +
      (mem (addr + .ofNat w k)).toNat * 2^(8 * k) := by
  rw [readBytesNatLE]

theorem readBytesNatLE_eq_toNatLE (k : Nat) :
    mem.readBytesNatLE addr k = (mem.readBytesLE addr k).toNatLE := by
  induction k generalizing addr with
  | zero => simp [readBytesLE, readBytesNatLE, ByteList.toNatLE_nil]
  | succ _ ih =>
    rw [readBytesLE_add, ByteList.toNatLE_append,
      readBytesNatLE_succ, ih]
    simp [length_readBytesLE, readBytesLE, ByteList.toNatLE]

theorem readBytesLE_eq_ofNatLE_Nat (k : Nat) :
    mem.readBytesLE addr k =
    .ofNatLE k (mem.readBytesNatLE addr k) := by
  conv => rhs; arg 1; rw [← mem.length_readBytesLE addr k]
  rw [readBytesNatLE_eq_toNatLE, ByteList.ofNatLE_toNatLE]

/-! ### writeBytesLE -/

theorem writeBytesLE_zero (bs : ByteList) :
    mem.writeBytesLE addr 0 bs = mem := by
  rw [writeBytesLE]

theorem writeBytesLE_succ (k : Nat) (bs : ByteList) :
    mem.writeBytesLE addr (k + 1) bs =
    writeBytesLE (fun x => if x = addr then bs.headD 0#8 else mem x)
      (addr + 1#w) k bs.tail := by
  simp [writeBytesLE]

theorem writeBytesLE_succ' (k : Nat) (bs : ByteList) :
    mem.writeBytesLE addr (k + 1) bs =
    (mem.writeBytesLE addr 1 bs).writeBytesLE (addr + 1#w) k bs.tail := by
  simp [writeBytesLE_succ, writeBytesLE_zero]

theorem writeBytesLE_nil (k : Nat) :
    mem.writeBytesLE addr k [] =
    mem.writeBytesLE addr k (.replicate k 0#8) := by
  induction k generalizing mem addr with
  | zero => rfl
  | succ _ ih => simp [writeBytesLE_succ, ih, List.replicate_succ]

theorem writeBytesLE_zero_cons (b : BitVec 8) (bs : ByteList) :
    mem.writeBytesLE addr 0 (b :: bs) = mem := by
  apply writeBytesLE_zero

theorem writeBytesLE_succ_cons (k : Nat) (b : BitVec 8) (bs : ByteList) :
    mem.writeBytesLE addr (k + 1) (b :: bs) =
    (mem.writeBytesLE addr 1 [b]).writeBytesLE (addr + 1#w) k bs := by
  simp only [writeBytesLE_succ, List.headD_eq_head?_getD,
    List.head?_cons, Option.getD_some, List.tail_cons,
    writeBytesLE_nil, List.replicate_zero]
  rfl

theorem writeBytesLE_cons (k : Nat) (b : BitVec 8) (bs : ByteList) :
    mem.writeBytesLE addr k (b :: bs) =
    if k = 0 then mem
    else (mem.writeBytesLE addr 1 [b]).writeBytesLE
      (addr + 1) k.pred bs := by
  cases _ : k with
  | zero => apply writeBytesLE_zero_cons
  | succ _ => apply writeBytesLE_succ_cons

theorem writeBytesLE_append (k : Nat) (bs₁ bs₂ : ByteList) :
    mem.writeBytesLE addr k (bs₁ ++ bs₂) =
    (mem.writeBytesLE addr (min k bs₁.length) bs₁).writeBytesLE
      (addr + .ofNat w (min k bs₁.length)) (k - bs₁.length) bs₂ := by
  induction bs₁ generalizing mem addr k bs₂ with
  | nil => simp [writeBytesLE_zero]
  | cons _ _ ih =>
    cases k with
    | zero => simp [writeBytesLE_zero]
    | succ _ =>
      simp only [List.cons_append, List.length_cons,
        Nat.add_min_add_right, Nat.reduceSubDiff]
      rw [writeBytesLE_succ_cons, ih]
      conv =>
        rhs; rw [writeBytesLE_succ_cons, BitVec.ofNat_add]; arg 2
        rw [BitVec.add_comm _ 1#w, ← BitVec.add_assoc]

theorem writeBytesLE_take (k : Nat) (bs : ByteList) :
    mem.writeBytesLE addr k (bs.take k) = mem.writeBytesLE addr k bs := by
  induction bs generalizing mem addr k with
  | nil => simp
  | cons _ _ ih =>
    cases k with
    | zero => apply writeBytesLE_zero
    | succ _ =>
      rw [writeBytesLE_cons, writeBytesLE_cons, writeBytesLE_succ_cons]
      simp only [List.take_succ_cons, Nat.add_eq_zero_iff,
        Nat.succ_ne_self, and_false, ↓reduceIte, writeBytesLE_zero,
        BitVec.ofNat_eq_ofNat, Nat.pred_eq_sub_one, Nat.sub_self,
        Nat.add_one_sub_one]
      rw [← ih, ← writeBytesLE_succ_cons]

theorem writeBytesLE_add (k₁ k₂ : Nat) (bs : ByteList) :
    mem.writeBytesLE addr (k₁ + k₂) bs =
    (mem.writeBytesLE addr k₁ bs).writeBytesLE
      (addr + .ofNat w k₁) k₂ (bs.drop k₁) := by
  induction k₁ generalizing mem addr k₂ bs with
  | zero => simp [writeBytesLE_zero]
  | succ _ ih =>
    conv => lhs; rw [Nat.add_assoc, Nat.add_comm 1, ih, writeBytesLE_succ']
    simp [ih, BitVec.ofNat_add, BitVec.add_assoc]

theorem writeBytesNatLE'_zero (n : Nat) :
    mem.writeBytesNatLE' addr 0 n = mem := by
  rw [writeBytesNatLE']

theorem writeBytesNatLE'_succ (k n : Nat) :
    mem.writeBytesNatLE' addr (k + 1) n =
    writeBytesNatLE' (fun x => if x = addr + .ofNat w k
        then .ofNat 8 (n / 2^(8 * k) % 256) else mem x) addr k n := by
  simp [writeBytesNatLE']

theorem writeBytesNatLE'_succ' (k n : Nat) :
    mem.writeBytesNatLE' addr (k + 1) n =
    (mem.writeBytesNatLE'
      (addr + .ofNat w k) 1 (n / 2^(8 * k))).writeBytesNatLE' addr k n := by
  simp [writeBytesNatLE']

theorem writeBytesNatLE'_succ'' (k n : Nat) (hk : k < 2^w) :
    writeBytesNatLE' mem addr (k + 1) n =
    writeBytesNatLE'
      (fun x ↦ if x == addr then .ofNat 8 (n % 256) else mem x)
      (addr + 1#w) k (n / 256) := by
  induction k generalizing mem addr n with
  | zero => simp [writeBytesNatLE']
  | succ k ih =>
    rw [writeBytesNatLE', ih _ _ _ (by omega), writeBytesNatLE'_succ]
    congr; funext x
    have ha : addr + 1#w + .ofNat w k = addr + .ofNat w (k + 1) := by
      rw [BitVec.ofNat_add, addr.add_assoc, BitVec.add_comm 1#w]
    let fk : Fin (2^w) := ⟨k + 1, hk⟩
    have hne := addr.add_ofNat_ne_self fk (by simp [fk])
    by_cases hx : x = addr
    · simp [hx, fk, hne.symm, ha]
    · by_cases hx' : x = addr + BitVec.ofNat w (k + 1)
      · simp only [hx', beq_iff_eq, hne, ↓reduceIte, BEq.rfl,
          Nat.reducePow, ha, fk]
        rw [Nat.div_div_eq_div_mul,
          Nat.mul_comm 256, Nat.mul_add, Nat.pow_add]
      · simp [hx', ha]

theorem writeBytesNatLE_zero (n : Nat) :
    mem.writeBytesNatLE addr 0 n = mem := by
  rw [writeBytesNatLE]

theorem writeBytesNatLE_succ (k n : Nat) :
    mem.writeBytesNatLE addr (k + 1) n =
    writeBytesNatLE (fun x => if x = addr then .ofNat 8 (n % 256) else mem x)
      (addr + 1#w) k (n / 256) := by
  simp [writeBytesNatLE]

theorem writeBytesNatLE_succ' (k n : Nat) :
    mem.writeBytesNatLE addr (k + 1) n =
    (mem.writeBytesNatLE addr 1 n).writeBytesNatLE
      (addr + 1#w) k (n / 256) := by
  simp [writeBytesNatLE]

theorem writeBytesNatLE_mod_cancel (k n : Nat) :
    mem.writeBytesNatLE addr k (n % 2^(8 * k)) =
    mem.writeBytesNatLE addr k n := by
  induction k generalizing mem addr n with
  | zero => simp [writeBytesNatLE_zero]
  | succ k ih =>
    have e₁ : 2^(8 * k) * 256 = 2^(8 * (k + 1)) := by
      rw [Nat.mul_add, Nat.pow_add]
    have e₂ : mem.writeBytesNatLE addr 1 (n % (2^(8 * k) * 256))
        = mem.writeBytesNatLE addr 1 n := by
      simp only [writeBytesNatLE, beq_iff_eq, e₁]
      funext x; by_cases h : x = addr <;> simp only [h, ↓reduceIte]; congr 1;
      rw [Nat.mod_mod_of_dvd]; rw [← e₁]; apply Nat.dvd_mul_left
    rw [writeBytesNatLE_succ', ← e₁, Nat.mod_mul_left_div_self, ih]
    rw [e₂, ← writeBytesNatLE_succ']

theorem writeBytesNatLE_add (k₁ k₂ : Nat) (n : Nat) :
    mem.writeBytesNatLE addr (k₁ + k₂) n =
    (mem.writeBytesNatLE addr k₁ n).writeBytesNatLE
      (addr + .ofNat w k₁) k₂ (n / 2^(8 * k₁)) := by
  induction k₁ generalizing mem addr k₂ n with
  | zero => simp [writeBytesNatLE_zero]
  | succ _ ih =>
    conv => lhs; rw [Nat.add_comm _ 1, Nat.add_assoc, Nat.add_comm,
      writeBytesNatLE_succ', ih, BitVec.add_assoc,
      BitVec.add_comm 1#w, ← BitVec.ofNat_add]
    conv => rhs; rw [writeBytesNatLE_succ']
    rw [show 256 = 2^8 from rfl, Nat.div_div_eq_div_mul,
        ← Nat.pow_add', Nat.mul_add]

theorem writeBytesNatLE_toNatLE_eq (k : Nat) (bs : ByteList) :
    mem.writeBytesNatLE addr k bs.toNatLE =
    mem.writeBytesLE addr k bs := by
  induction k generalizing mem addr bs with
  | zero => simp [writeBytesLE, writeBytesNatLE]
  | succ _ ih =>
    rw [writeBytesLE_succ', writeBytesNatLE_succ',
      ← ih, ByteList.toNatLE_tail]; congr; rw [writeBytesLE_succ,
      writeBytesLE_zero, writeBytesNatLE_succ,
      writeBytesNatLE_zero, bs.headD_zero]

theorem writeBytesLE_ofNatLE_eq (k n : Nat) :
    mem.writeBytesLE addr k (.ofNatLE k n) =
    mem.writeBytesNatLE addr k n := by
  induction k generalizing mem addr n with
  | zero => rw [writeBytesNatLE_zero, writeBytesLE_zero]
  | succ _ ih =>
    rw [writeBytesNatLE_succ', writeBytesLE_succ', ← ih]
    conv => lhs; arg 4; rw [ByteList.ofNatLE_succ, List.tail_cons]
    congr; rw [writeBytesNatLE_succ, writeBytesNatLE_zero,
      writeBytesLE_succ, writeBytesLE_zero, ByteList.ofNatLE_succ,
      List.headD_cons, BitVec.ofNat_mod_cancel]

theorem writeBytesNatLE'_eq (k n : Nat) (hk : k ≤ 2^w) :
    mem.writeBytesNatLE' addr k n =
    mem.writeBytesNatLE addr k n := by
  induction k generalizing mem addr n with
  | zero => simp [writeBytesNatLE', writeBytesNatLE]
  | succ k ih =>
    rw [mem.writeBytesNatLE'_succ'' _ _ _ hk, writeBytesNatLE]
    apply ih; omega

theorem writeBytesNatLE'_toNatLE_eq (k : Nat) (bs : ByteList) (hk : k ≤ 2^w) :
    mem.writeBytesNatLE' addr k bs.toNatLE =
    mem.writeBytesLE addr k bs := by
  rw [writeBytesNatLE'_eq _ _ _ _ hk]
  apply writeBytesNatLE_toNatLE_eq

theorem writeBytesLE_ofNatLE_eq' (k n : Nat) (hk : k ≤ 2^w) :
    mem.writeBytesLE addr k (.ofNatLE k n) =
    mem.writeBytesNatLE' addr k n := by
  rw [writeBytesNatLE'_eq _ _ _ _ hk]
  apply writeBytesLE_ofNatLE_eq

/-! ### BytesLoadedLE -/

theorem BytesLoadedLE_nil : mem.BytesLoadedLE addr [] := by
  simp [BytesLoadedLE, readBytesLE_zero]

theorem BytesLoadedLE_cons (b : BitVec 8) (bs : ByteList) :
    mem.BytesLoadedLE addr (b :: bs) ↔
    mem.BytesLoadedLE addr [b] ∧ mem.BytesLoadedLE (addr + 1#w) bs := by
  rw [show b :: bs = [b] ++ bs from by rfl]
  apply readBytesLE_length_append_eq_append_iff

theorem BytesLoadedLE_append (bs₁ bs₂ : ByteList) :
    mem.BytesLoadedLE addr (bs₁ ++ bs₂) ↔
    mem.BytesLoadedLE addr bs₁ ∧
    mem.BytesLoadedLE (addr + .ofNat w bs₁.length) bs₂ := by
  apply readBytesLE_length_append_eq_append_iff

theorem BytesLoadedLE_ofBitVecLE_iff (len : Nat) {w : Nat} (bv : BitVec w) :
    mem.BytesLoadedLE addr (.ofBitVecLE len bv) ↔
    mem.readBytesLE addr len = .ofBitVecLE len bv := by
  simp [BytesLoadedLE, ByteList.length_ofBitVecLE]

/-! ### AlignedBytesLoadedLE -/

theorem AlignedBytesLoadedLE_nil (ha : addr.Aligned) :
    mem.AlignedBytesLoadedLE addr [] :=
  ⟨ha, mem.BytesLoadedLE_nil addr⟩

theorem AlignedBytesLoadedLE_append (bs₁ bs₂ : ByteList) :
    mem.AlignedBytesLoadedLE addr (bs₁ ++ bs₂) ↔
    mem.AlignedBytesLoadedLE addr bs₁ ∧
    mem.BytesLoadedLE (addr + .ofNat w bs₁.length) bs₂ := by
  constructor
  · intro h; have ha := (BytesLoadedLE_append _ _ _ _).mp h.bytesLoadedLE
    exact ⟨⟨h.aligned, ha.left⟩, ha.right⟩
  · intro ⟨hl, hr⟩
    exact ⟨hl.aligned, (mem.BytesLoadedLE_append addr bs₁ bs₂).mpr
      ⟨hl.bytesLoadedLE, hr⟩⟩

theorem AlignedBytesLoadedLE_append'
    (bs₁ bs₂ : ByteList) (h : 4 ∣ bs₁.length) :
    mem.AlignedBytesLoadedLE addr (bs₁ ++ bs₂) ↔
    mem.AlignedBytesLoadedLE addr bs₁ ∧
    mem.AlignedBytesLoadedLE (addr + .ofNat w bs₁.length) bs₂ := by
  constructor
  · rw [AlignedBytesLoadedLE_append]; intro ⟨hl, hr⟩
    refine ⟨hl, ⟨?_, hr⟩⟩; have ha := hl.aligned
    rw [Address.Aligned] at ha ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases 2 ≤ w
    · have h4 : 4 ∣ 2^w := by
        rw [show w = 2 + (w - 2) by lia, Nat.pow_add]
        apply Nat.dvd_mul_right
      rw [Nat.dvd_mod_iff h4]; apply Nat.dvd_add ha
      rw [Nat.dvd_mod_iff h4]; assumption
    · have hw : w = 0 ∨ w = 1 := by omega
      rcases hw with rfl | rfl <;> omega
  · intro ⟨hl, hr⟩; rw [AlignedBytesLoadedLE_append]
    exact ⟨hl, hr.bytesLoadedLE⟩

theorem AlignedBytesLoadedLE_ofBitVecLE_iff
    (len : Nat) {w : Nat} (bv : BitVec w) :
    mem.AlignedBytesLoadedLE addr (.ofBitVecLE len bv) ↔
    4 ∣ addr.toNat ∧ mem.readBytesLE addr len = .ofBitVecLE len bv := by
  constructor
  · intro ha; constructor
    · exact ha.aligned
    · apply (BytesLoadedLE_ofBitVecLE_iff _ _ _ _).mp ha.bytesLoadedLE
  · intro ⟨ha, hb⟩; constructor
    · exact ha
    · apply (BytesLoadedLE_ofBitVecLE_iff _ _ _ _).mpr hb


end Memory
end Bignum
