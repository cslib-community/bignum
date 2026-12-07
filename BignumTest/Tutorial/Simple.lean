/-
Copyright (c) 2026 Guilherme Lima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Guilherme Lima
-/
module

import Bignum
open Bignum Bignum.Arm

/-! # Proving a simple property about `simple.S` -/

def simple : ByteList :=
  [0x22, 0x00, 0x00, 0x8b,      -- add x2, x1, x0
   0x42, 0x00, 0x01, 0xcb]      -- sub x2, x2, x1

theorem simple_spec (pc a b : BitVec 64) :
    arm.Ensures
    (fun s ↦                    -- precondition
      s.AlignedBytesLoaded pc simple ∧
      s.read PC = pc ∧
      s.read X0 = a ∧
      s.read X1 = b)
    (fun s ↦                    -- postcondition
      s.read PC = pc + 8 ∧
      s.read X2 = a)
    (MayChange [PC, X2]) := by  -- frame
  simp [Rel.Ensures]; intro s hl hPC hX0 hX1
  have hLSL : ShiftType.ofBitVec 0#2 = .LSL := rfl
  -- First instruction: add x2, x1, x0
  have h₁ := s.decode_cons hl rfl
  simp [simple, ByteList.toBitVecLE, BitVec.cast, Decode.decode,
    Decode.addOp, hLSL, shifted_LSL_zero] at h₁
  obtain ⟨⟨_, hdec₁⟩, hl₁⟩ := h₁
  apply Rel.Eventually.step
  · simp [arm, hPC, hdec₁, Rel.Seq, Component.Assign, ADD]
  · intro s₁ hs₁
    simp [arm, hPC, hdec₁, Rel.Seq, Component.Assign, ADD] at hs₁
    have hPC₁ : s₁.read PC = pc + 4#64 := by
      subst s₁
      simp [State.read, XREG, PC, registers, Component.compose,
        Component.element]
    -- Second instruction: sub x2, x2, x1
    have h₂ := s₁.decode_cons (by subst s₁; exact hl₁) rfl
    simp [ByteList.toBitVecLE, BitVec.cast, Decode.decode, Decode.addOp,
      hLSL, shifted_LSL_zero] at h₂
    obtain ⟨⟨_, hdec₂⟩, -⟩ := h₂
    apply Rel.Eventually.step
    · simp [arm, hPC₁, hdec₂, Rel.Seq, Component.Assign, SUB]
    · intro s₂ hs₂
      simp [arm, hPC₁, hdec₂, Rel.Seq, Component.Assign, SUB] at hs₂
      subst s₁ s₂
      apply Rel.Eventually.base
      simp only [State.read, XREG, PC, registers, Component.compose,
        Component.element] at hX0 hX1 hPC ⊢
      simp at hX0 hX1
      simp [MayChange, Rel.Seq, Component.Assigns, Component.Assign]
      constructor
      · constructor
        · bv_omega
        · rw [hX0, BitVec.add_comm, BitVec.add_sub_cancel]
      · exists { s with _PC := pc + 4#64 + 4#64 }
        refine ⟨⟨pc + 4#64 + 4#64, rfl⟩, rfl,
          ⟨s._registers 1#5 + s._registers 0#5 - s._registers 1#5, ?_⟩, ?_⟩
        · funext i; split <;> rfl
        · simp
