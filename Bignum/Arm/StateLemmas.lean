/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Lima
-/
module

public import Bignum.Arm.Component
public import Bignum.Arm.Instruction

@[expose] public section

/-! # Theorems about ARM state -/

namespace Bignum.Arm

/-! ## Registers -/

theorem XZR_zero : XZR = .rvalue 0 := by
  rfl

theorem WZR_zero : WZR = .rvalue 0 := by
  rfl

theorem ZR_zero (w : Nat) : @ZR w = .rvalue 0 := by
  rfl

theorem XREG31_zero : XREG 31#5 = .rvalue 0 := by
  rfl

theorem WREG31_zero : WREG 31#5 = .rvalue 0 := by
  rfl

theorem zero_register {n : Nat} : @ZR n = (.rvalue 0) ∧
    XZR = (.rvalue 0) ∧ XREG 31 = (.rvalue 0) ∧
    WZR = (.rvalue 0) ∧ WREG 31 = (.rvalue 0) := by
  simp [ZR_zero, XZR_zero, XREG31_zero, WZR_zero, WREG31_zero]

theorem XZR_ZR : XZR = ZR := by
  rw [XZR_zero, ZR_zero]

theorem WZR_ZR : WZR = ZR := by
  rw [WZR_zero, ZR_zero]

theorem shifted_LSL_zero {w : Nat} (reg : Component State (BitVec w)) :
    reg.shifted .LSL 0 = reg := by
  simp [Component.shifted]

theorem shifted_LSR_zero {w : Nat} (reg : Component State (BitVec w)) :
    reg.shifted .LSR 0 = reg := by
  simp [Component.shifted]

theorem shifted_ASR_zero {w : Nat} (reg : Component State (BitVec w)) :
    reg.shifted .ASR 0 = reg := by
  simp [Component.shifted]

theorem shifted_ROR_zero {w : Nat} (reg : Component State (BitVec w)) :
    reg.shifted .ROR 0 = reg := by
  simp [Component.shifted, BitVec.rotateRight_def]

/-! ## Condition codes -/

theorem condition_EQ (s : State) :
    s.condition .EQ = s.read ZF := by rfl

theorem condition_NE (s : State) :
    s.condition .NE = !s.read ZF := by rfl

theorem condition_CS (s : State) :
    s.condition .CS = s.read CF := by rfl

theorem condition_HS (s : State) :
    s.condition .HS = s.read CF := by rfl

theorem condition_CC (s : State) :
    s.condition .CC = !s.read CF := by rfl

theorem condition_LO (s : State) :
    s.condition .LO = !s.read CF := by rfl

theorem condition_MI (s : State) :
    s.condition .MI = s.read NF := by rfl

theorem condition_PL (s : State) :
    s.condition .PL = !s.read NF := by rfl

theorem condition_VS (s : State) :
    s.condition .VS = s.read VF := by rfl

theorem condition_VC (s : State) :
    s.condition .VC = !s.read VF := by rfl

theorem condition_HI (s : State) :
    s.condition .HI = (s.read CF && !s.read ZF) := by rfl

theorem condition_LS (s : State) :
    s.condition .LS = !(s.read CF && !s.read ZF) := by rfl

theorem condition_GE (s : State) :
    s.condition .GE = (s.read NF == s.read VF) := by rfl

theorem condition_LT (s : State) :
    s.condition .LT = !(s.read NF == s.read VF) := by rfl

theorem condition_GT (s : State) :
    s.condition .GT = (!s.read ZF && (s.read NF == s.read VF)) := by rfl

theorem condition_LE (s : State) :
    s.condition .LE = !(!s.read ZF && (s.read NF == s.read VF)) := by rfl

theorem condition_AL (s : State) :
    s.condition .AL = true := by rfl

theorem condition_NV (s : State) :
    s.condition .NV = true := by rfl

theorem condition_EQ_not_NE (s : State) :
    s.condition .EQ = !s.condition .NE := by
  rw [condition_EQ, condition_NE, Bool.not_not]

theorem condition_CS_not_CC (s : State) :
    s.condition .CS = !s.condition .CC := by
  rw [condition_CS, condition_CC, Bool.not_not]

theorem condition_MI_not_PL (s : State) :
    s.condition .MI = !s.condition .PL := by
  rw [condition_MI, condition_PL, Bool.not_not]

theorem condition_VS_not_VC (s : State) :
    s.condition .VS = !s.condition .VC := by
  rw [condition_VS, condition_VC, Bool.not_not]

theorem condition_HI_not_LS (s : State) :
    s.condition .HI = !s.condition .LS := by
  rw [condition_HI, condition_LS, Bool.not_not]

theorem condition_GE_not_LT (s : State) :
    s.condition .GE = !s.condition .LT := by
  rw [condition_GE, condition_LT, Bool.not_not]

theorem condition_GT_not_LE (s : State) :
    s.condition .GT = !s.condition .LE := by
  rw [condition_GT, condition_LE, Bool.not_not]

theorem condition_AL_NV (s : State) :
    s.condition .AL = s.condition .NV := by
  rw [condition_AL, condition_NV]

theorem condition_invert (s : State) (c : Condition) :
    s.condition (c.invert) =
    if c = .AL ∨ c = .NV then s.condition c
    else !(s.condition c) := by
  cases c <;> simp [Condition.invert,
    condition_EQ_not_NE, condition_CS_not_CC, condition_MI_not_PL,
    condition_VS_not_VC, condition_HI_not_LS, condition_GE_not_LT,
    condition_GT_not_LE, condition_AL_NV]

/-! ## Memory -/

theorem read_bytes (s : State) (addr : Address 64) (len : Nat) :
    s.read (bytes addr len) = (s.read memory).readBytesLE addr len := by
  rfl

theorem write_bytes
    (s : State) (addr : Address 64) (len : Nat) (bs : ByteList) :
    s.write (bytes addr len) bs =
    s.write memory ((s.read memory).writeBytesLE addr len bs) := by
  rfl

theorem length_read_bytes (s : State) (addr : Address 64) (len : Nat) :
    (s.read (bytes addr len)).length = len := by
  rw [read_bytes, Memory.length_readBytesLE]

theorem ofBitVecLE_toBitVecLE_read_bytes
    (s : State) (addr : Address 64) (len : Nat) :
    .ofBitVecLE len (s.read (bytes addr len)).toBitVecLE =
    s.read (bytes addr len) := by
  conv => lhs; arg 1; rw [← length_read_bytes s addr len]
  apply ByteList.ofBitVecLE_toBitVecLE

namespace State

variable (s : State) (addr : Address 64)

theorem BytesLoaded_nil : s.BytesLoaded addr [] := by
  rw [BytesLoaded]; apply Memory.BytesLoadedLE_nil

theorem BytesLoaded_ofBitVecLE_iff (len : Nat) {w : Nat} (bv : BitVec w) :
    s.BytesLoaded addr (.ofBitVecLE len bv) ↔
    s.read (bytes addr len) = .ofBitVecLE len bv := by
  rw [BytesLoaded, read_bytes]
  apply Memory.BytesLoadedLE_ofBitVecLE_iff

theorem AlignedBytesLoaded_nil (ha : addr.Aligned) :
    s.AlignedBytesLoaded addr [] := by
  rw [AlignedBytesLoaded]
  apply Memory.AlignedBytesLoadedLE_nil _ _ ha

theorem AlignedBytesLoaded_ofBitVecLE_iff
    (len : Nat) {w : Nat} (bv : BitVec w) :
    s.AlignedBytesLoaded addr (.ofBitVecLE len bv) ↔
    addr.Aligned ∧ s.read (bytes addr len) = .ofBitVecLE len bv := by
  rw [AlignedBytesLoaded, read_bytes]
  apply Memory.AlignedBytesLoadedLE_ofBitVecLE_iff

end State

end Bignum.Arm
