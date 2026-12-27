/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCoilLayers

/-! # Magnetic pressure jumps on the two nominal burning cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Fields MeasureTheory Burn.Operating Forms PhaseData
open CoilControl CoilControl.SmoothBoundary Vacuum

private theorem scale_square_jump {l μ p q : ℝ} (pl : 0 < l) {a b : Space}
    (e : ‖b‖^2 - ‖a‖^2 = 2*(μ*(p-q)/l^2)) :
    ‖l • b‖^2 - ‖l • a‖^2 = 2*μ*(p-q) := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← mul_sub,e]
  field_simp

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E)

/-- Jump equalities for the physical field on both sides, including the vacuum correction. -/
def TraceVacuum.ChargedJumps (H : Space → Space) (μ : ℝ) (a b : Layer) : Prop :=
  ∀ t : ℝ, t ∈ I → ∀ r : AnglePoint,
    (‖v.G (torusMap v.R v.z r)‖^2 - ‖v.F (torusMap v.R v.z r)‖^2 =
      2*μ*(a.pascal (10^20) t - b.pascal (9*10^19) t)) ∧
    (‖H (torusMap v.S v.w r) + v.correction.Y (torusMap v.S v.w r)‖^2 -
      ‖v.G (torusMap v.S v.w r)‖^2 = 2*μ*b.pascal (9*10^19) t)

theorem TraceVacuum.charged_jumps {Ω : Set Space} {H : Space → Space}
    {μ : ℝ} (pl : 0 < l) (vac : VacuumField Ω H) (sub : K ⊆ Ω)
    (ej : j = jet K 0 H)
    (hi : ∀ r, ‖B r‖^2 - ‖A r‖^2 = 2*(μ*(480652.9902-432587.69118)/l^2))
    (ho : ∀ r, ‖E r‖^2 - ‖D r‖^2 = 2*(μ*(432587.69118-0)/l^2))
    (a b : Layer) : v.ChargedJumps H μ a b := by
  have ev (p : ↥K) : jetValue j p = H p := by rw [ej,jetValue_vacuum vac sub]
  intro t _ r
  have h := v.trace₄ r
  rw [ev] at h
  change H _ + _ = _ at h
  rw [v.trace₁,v.trace₂,v.trace₃,h,Layer.pascal_eq,Layer.pascal_eq,
    scale_square_jump pl (hi r),scale_square_jump pl (ho r)]
  norm_num [Fusion.keV]

end PlasmaLean.Circular.Construction.Flow.Persist
