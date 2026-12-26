/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrameLift

/-! # Physical surface mass controlled by half-order Fourier mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Fields Real MeasureTheory CoilControl CoilControl.Newton CoilControl.SmoothBoundary

/-- Specialize the area and Parseval estimate to the unweighted real trace. -/
theorem poly_mass_upper (i : CurvedFace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      weightedRow i h h ≤ C * modeMass S a := by
  obtain ⟨C,pC,bound⟩ := fourier_mass i (b := 1) continuous_const
  refine ⟨C,pC,?_⟩
  intro S a h eq
  have e : Complex.reCLM ∘ facePoly S a = h := by
    funext q
    simp [eq]
  simpa only [e,mul_one] using bound S a Complex.reCLM (by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa using Complex.abs_re_le_norm z)

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
