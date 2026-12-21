/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilCorrection
public import PlasmaLean.Design.CircularCoilFredholm

/-! # Finite current correction for a Fredholm shape derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology

variable {X H Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {F : X × H → Y} {h : H} {L : X →L[ℝ] Y} {D : H →L[ℝ] Y} {S : Set H}

/-- Solve on a closed complement of the shape kernel, then return the
correction in the original shape space. -/
theorem correct_fredholm
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h))
    (fred : L.IsFredholm)
    (ann : ∀ ℓ : Y →L[ℝ] ℝ, (∀ y ∈ L.range, ℓ y = 0) → (∀ v ∈ S, ℓ (D v) = 0) → ℓ = 0) :
    ∃ t : Finset H, (↑t : Set H) ⊆ S ∧ Corrects F h t := by
  obtain ⟨M,cl,inj,rng⟩ := exists_complement fred
  let _ : CompleteSpace M := cl.completeSpace_coe
  let _ : FiniteDimensional ℝ (Y ⧸ (L.comp M.subtypeL).range) := by
    rw [rng]
    exact finite_quotient fred
  let A := M.subtypeL.prodMap (ContinuousLinearMap.id ℝ H)
  have smooth : ContDiffAt ℝ 1 (F ∘ A) (0,h) := hf.comp (f := ⇑A) (0,h) A.contDiff.contDiffAt
  have der : HasFDerivAt (F ∘ A) ((L.comp M.subtypeL).coprod D) (0,h) :=
    df.comp (0,h) A.hasFDerivAt
  obtain ⟨t,sub,g,z,c,e⟩ := correct_restricted (S := S) smooth base der inj
    (by rw [rng]; exact fred.isClosed_range) (by rwa [rng])
  let B := M.subtypeL.prodMap (ContinuousLinearMap.id ℝ (↥t → ℝ))
  exact ⟨t,sub,B ∘ g,by rw [Function.comp_apply,z,map_zero],
    B.continuous.continuousAt.comp c,e⟩

end PlasmaLean.Circular.CoilControl
