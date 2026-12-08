/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

public import Bignum.Arm.Arm
public import Bignum.Arm.StateLemmas

@[expose] public section

/-! # Theorems about ARM semantics -/

namespace Bignum.Arm
namespace State

variable (s : State) (addr : Address 64) (instr : Rel State State)

/-! ## Instruction decoding -/

theorem fetch_iff (data : BitVec 32) :
    s.fetch addr = data ↔ s.BytesLoaded addr (.ofBitVecLE 4 data) := by
  have hb := ByteList.ofBitVecLE_toBitVecLE_of_length_eq _
    (length_read_bytes s addr 4) (by rw [length_read_bytes])
  rw [s.BytesLoaded_ofBitVecLE_iff]; constructor
  · intro h; subst h; exact hb.symm
  · intro h; exact ByteList.ofBitVecLE_inj _ _ rfl (hb.trans h)

theorem fetch_aligned_iff (ha : addr.Aligned) (data : BitVec 32) :
    s.fetch addr = data ↔ s.AlignedBytesLoaded addr (.ofBitVecLE 4 data) := by
  rw [AlignedBytesLoaded, fetch_iff, BytesLoaded]
  constructor
  · intro h; exact ⟨ha, h⟩
  · intro h; exact h.bytesLoadedLE

theorem decode_eq_none_iff : s.decode addr = none ↔
    ¬ addr.Aligned ∨ Decode.decode (s.fetch addr) = none := by
  rw [decode]; cases _ : Decode.decode (s.fetch addr) <;>
    split <;> simp_all [← Address.aligned_iff]

theorem decode_eq_some_iff (data : BitVec 32) (instr : Rel State State) :
    s.decode addr = some (data, instr) ↔
    s.AlignedBytesLoaded addr (.ofBitVecLE 4 data) ∧
    Decode.decode (s.fetch addr) = some instr := by
  constructor
  · simp [decode]; intro h4 h
    constructor <;> split at h <;> injections <;> try contradiction
    · refine ⟨(addr.aligned_iff).mp h4, ?_⟩
      subst data; rw [Memory.BytesLoadedLE, ByteList.length_ofBitVecLE,
        ← read_bytes, fetch]
      exact (ByteList.ofBitVecLE_toBitVecLE_of_length_eq _
        (length_read_bytes s addr 4) _).symm
    · subst instr; assumption
  · intro ⟨ha, hd⟩; simp [decode, hd]
    constructor
    · exact (addr.aligned_iff).mpr ha.aligned
    · exact (s.fetch_iff_of_aligned _ ha.aligned data).mpr ha

theorem decode_def : s.Decode addr instr ↔
    ∃ data, s.AlignedBytesLoaded addr (.ofBitVecLE 4 data) ∧
      s.decode addr = some (data, instr) := by
  rw [Decode]; constructor
  · simp [decode_eq_some_iff]
  · intro ⟨data, _, _⟩; exists data

theorem decode_cons {addr : Address 64} {bs bs' : ByteList} {data : BitVec 32}
    (ha : s.AlignedBytesLoaded addr bs)
    (hpop : bs.popBitVecLE 4 = some (data, bs'))
    ⦃instr : Rel State State⦄
    (hdec : Decode.decode data = some instr) :
    s.Decode addr instr ∧ s.AlignedBytesLoaded (addr + 4#64) bs' := by
  rcases (ByteList.popBitVecLE_eq_some_iff _ _ _ _).mp hpop with
    ⟨hn, htb, rfl⟩
  have h4 : (bs.take 4).length = 4 := by
    rw [List.length_take, Nat.min_eq_left hn]
  have := (Memory.AlignedBytesLoadedLE_append' (s.read memory) addr
    (bs.take 4) (bs.drop 4) (by rw [h4]; exact Nat.dvd_refl 4)).mp
    (by rw [List.take_append_drop]; exact ha)
  rw [h4] at this
  refine ⟨?_, this.2⟩
  have hd : bs.take 4 = ByteList.ofBitVecLE 4 data := by
    rw [← ByteList.ofBitVecLE_toBitVecLE_of_length_eq (bs.take 4) h4
      (by rw [h4]), htb]
    simp
  have ha' : s.AlignedBytesLoaded addr (.ofBitVecLE 4 data) :=
    hd ▸ this.1
  apply (s.decode_def _ _).mpr; refine ⟨data, ha', ?_⟩
  exact (s.decode_eq_some_iff _ _ _).mpr
    ⟨ha', (s.fetch_eq_of_AlignedBytesLoaded _ _ ha') ▸ hdec⟩

end State
end Bignum.Arm
