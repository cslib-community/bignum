/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

@[expose] public section

/-! # Memory operations -/

namespace Bignum

/-! ## Byte list -/

/-- List of bytes. -/
abbrev ByteList := List (BitVec 8)

namespace ByteList

/--
Converts little-endian byte list `bs` to a natural number.
-/
def toNatLE (bs : ByteList) : Nat :=
  bs.foldr (fun b n ↦ b.toNat + n <<< 8) 0

/--
Converts natural number `n` to a little-endian byte list of `len` bytes.
Truncates the returned list to `len` bytes if `n` is too large.
-/
def ofNatLE (len n : Nat) : ByteList :=
  match len with
  | 0 => []
  | k + 1 => .ofNat 8 n :: ofNatLE k (n >>> 8)

/--
Converts integer `i` to a little-endian byte list of `len` bytes.
Truncates the returned list to `len` bytes if `i` is too small or too large.
-/
def ofIntLE (len : Nat) (i : Int) : ByteList :=
  ofNatLE len $ Int.natAbs (i % 256^len)

/--
Converts little-endian byte list `bs` to a bitvector.
-/
def toBitVecLE (bs : ByteList) : BitVec (bs.length * 8) :=
  match bs with
  | [] => 0#0
  | b :: bs => (toBitVecLE bs ++ b).cast (by simp [Nat.succ_mul])

/--
Converts bitvector `bv` to a little-endian byte list of `len` bytes.
Truncates the returned list to `len` bytes if `bs` is too small or too large.
-/
def ofBitVecLE (len : Nat) {w : Nat} (bv : BitVec w) : ByteList :=
  match len with
  | 0 => []
  | k + 1 => bv.extractLsb' 0 8 :: ofBitVecLE k (bv.extractLsb' 8 w)

/--
Pops `n` least-significant bytes from little-endian byte list `bs`.
-/
def popLE (bs : ByteList) (n : Nat) : Option (ByteList × ByteList) :=
  if n ≤ bs.length then
    (bs.take n, bs.drop n)
  else
    none

theorem popLE_eq_none_iff (bs : ByteList) (n : Nat) :
    ByteList.popLE bs n = none ↔ n > bs.length := by
  simp [popLE]

theorem popLE_eq_some_iff (bs bs₁ bs₂ : ByteList) (n : Nat) :
    ByteList.popLE bs n = some (bs₁, bs₂) ↔
    n ≤ bs.length ∧ bs.take n = bs₁ ∧ bs.drop n = bs₂ := by
  simp [popLE]

/--
Pops `n` least-significant bytes as a natural number from
little-endian byte list `bs`.
-/
def popNatLE (bs : ByteList) (n : Nat) : Option (Nat × ByteList) :=
  match bs.popLE n with
  | none => none
  | some (l, r) => some (l.toNatLE, r)

/--
Pops `n` least-significant bytes as a bitvector from
little-endian byte list `bs`.
-/
def popBitVecLE (bs : ByteList) (n : Nat) :
    Option ((BitVec (8 * n)) × ByteList) :=
  match h : bs.popLE n with
  | none => none
  | some (l, r) => some (
      l.toBitVecLE.cast (by
        rcases (bs.popLE_eq_some_iff _ _ _).mp h with ⟨_, rfl, rfl⟩
        rw [List.length_take, Nat.min_eq_left, Nat.mul_comm]
        assumption),
      r)

end ByteList

/-! ## Byte-addressable memory -/

/-- Memory address. -/
abbrev Address (w : Nat) := BitVec w

namespace Address

/-- Asserts that address `addr` is 4-byte aligned. -/
def Aligned {w : Nat} (addr : Address w) : Prop := 4 ∣ addr.toNat

/-- Tests whether address `addr` is 4-byte aligned. -/
def aligned {w : Nat} (addr : Address w) : Bool := addr &&& 3#w == 0#w

theorem aligned_iff {w : Nat} (addr : Address w) :
    addr.aligned ↔ addr.Aligned := by
  simp only [aligned, Aligned, beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod]
  have h := addr.isLt
  rw [← Nat.mod_eq_of_lt h, ← Nat.and_mod_two_pow, Nat.mod_eq_of_lt h,
    show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by lia)]
  lia

instance {w : Nat} (addr : Address w) : Decidable (addr.Aligned) :=
  decidable_of_iff (addr.aligned) (addr.aligned_iff)

end Address

/-- Byte-addressable memory. -/
abbrev Memory (w : Nat) := Address w → BitVec 8

namespace Memory

/-- The all zeros memory. -/
def allZeros {w : Nat} : Memory w :=
  fun _ ↦ 0#8

/-- The all ones memory. -/
def allOnes {w : Nat} : Memory w :=
  fun _ ↦ .allOnes 8

/--
Reads `len` bytes from memory starting at offset `addr`.
Returns a little-endian byte list.
-/
def readBytesLE {w : Nat} (mem : Memory w)
    (addr : Address w) (len : Nat) : ByteList :=
  match len with
  | 0 => []
  | k + 1 => mem addr :: mem.readBytesLE (addr + 1#w) k

/--
Reads `len` bytes from memory starting at offset `addr`.
Returns a little-endian encoded natural number.

This definition corresponds to the read method s2n-bignum's `bytes`.
-/
def readBytesNatLE {w : Nat} (mem : Memory w)
    (addr : Address w) (len : Nat) : Nat :=
  match len with
  | 0 => 0
  | k + 1 =>
    mem.readBytesNatLE addr k + (mem (addr + .ofNat _ k)).toNat * 2^(8 * k)

/--
Writes `len` bytes from `bs` to memory starting at offset `addr`.
Assumes that `bs` is little-endian encoded.  Returns the updated memory.
-/
def writeBytesLE {w : Nat} (mem : Memory w)
    (addr : Address w) (len : Nat) (bs : ByteList) : Memory w :=
  match len with
  | 0 => mem
  | k + 1 =>
    writeBytesLE (fun x ↦ if x == addr then bs.headD 0#8 else mem x)
      (addr + 1#w) k bs.tail

/--
Writes `len` bytes from `n` to memory starting at offset `addr`.
Assumes that `n` is little-endian encoded.  Returns the updated memory.

This definition corresponds to the write method of s2n-bignum's `bytes`.
The writing is done in reverse order, i.e., from the end to the beginning of
the address space (from `addr+k` to `addr`).  We cannot prove that this
function is equivalent to `writeBytesLE` or `writeBytesNatLE`, unless we
assume `len ≤ 2^w`.  See `writeBytesNatLE'_eq`.
-/
def writeBytesNatLE' {w : Nat} (mem : Memory w)
    (addr : Address w) (len : Nat) (n : Nat) : Memory w :=
  match len with
  | 0 => mem
  | k + 1 =>
    writeBytesNatLE' (fun x ↦
        if x == addr + .ofNat _ k
        then .ofNat 8 (n / 2^(8 * k) % 2^8)
        else mem x)
      addr k n

/--
Alternative version of `writeBytesNatLE'` which performs the writing in
direct order, from the beginning to the end of the address space.  This
function is equivalent to `writeBytesLE ∘ ByteList.ofNat`.
-/
def writeBytesNatLE {w : Nat} (mem : Memory w)
    (addr : Address w) (len : Nat) (n : Nat) : Memory w :=
  match len with
  | 0 => mem
  | k + 1 =>
    writeBytesNatLE
      (fun x ↦ if x == addr then .ofNat 8 (n % 256) else mem x)
      (addr + 1#w) k (n / 256)

/--
Asserts that byte list `bs` is loaded on memory at address `addr`.
-/
def BytesLoadedLE {w : Nat} (mem : Memory w)
    (addr : Address w) (bs : ByteList) : Prop :=
  mem.readBytesLE addr bs.length = bs

/--
Tests whether byte list `bs` is loaded on memory at address `addr`.
-/
def bytesLoadedLE {w : Nat} (mem : Memory w)
    (addr : Address w) (bs : ByteList) : Bool :=
  mem.readBytesLE addr bs.length == bs

theorem bytesLoadedLE_iff {w : Nat} (mem : Memory w)
    (addr : Address w) (bs : ByteList) :
    mem.bytesLoadedLE addr bs ↔ mem.BytesLoadedLE addr bs := by
  rw [bytesLoadedLE, BytesLoadedLE]; constructor
  · exact eq_of_beq
  · intro h; simp [h]

instance {w : Nat} (mem : Memory w) (addr : Address w) (bs : ByteList) :
    Decidable (BytesLoadedLE mem addr bs) :=
  decidable_of_iff (bytesLoadedLE mem addr bs)
    (bytesLoadedLE_iff mem addr bs)

/--
Asserts that byte list `bs` is loaded at 4-byte aligned address `addr`.
-/
structure AlignedBytesLoadedLE {w : Nat} (mem : Memory w)
    (addr : Address w) (bs : ByteList) : Prop where
  /-- Address `addr` is 4-byte aligned. -/
  aligned : addr.Aligned
  /-- Byte list `bs` is loaded at address `addr`. -/
  bytesLoadedLE : mem.BytesLoadedLE addr bs

/--
Tests whether byte list `bs` is loaded at 4-byte aligned address `addr`.
-/
def alignedBytesLoadedLE {w : Nat} (mem : Memory w)
    (addr : Address w) (bs : ByteList) : Bool :=
  addr.aligned && mem.bytesLoadedLE addr bs

theorem alignedBytesLoadedLE_iff {w : Nat}
    (mem : Memory w) (addr : Address w) (bs : ByteList) :
    mem.alignedBytesLoadedLE addr bs ↔
    mem.AlignedBytesLoadedLE addr bs := by
  simp only [alignedBytesLoadedLE, Bool.and_eq_true]
  constructor <;> intro ⟨hl, hr⟩
  · exact ⟨addr.aligned_iff.mp hl, (mem.bytesLoadedLE_iff _ _).mp hr⟩
  · exact ⟨addr.aligned_iff.mpr hl, (mem.bytesLoadedLE_iff _ _ ).mpr hr⟩

instance {w : Nat} (mem : Memory w) (addr : Address w) (bs : ByteList) :
    Decidable (mem.AlignedBytesLoadedLE addr bs) :=
  decidable_of_iff (mem.alignedBytesLoadedLE addr bs)
    (mem.alignedBytesLoadedLE_iff addr bs)

end Memory
end Bignum
