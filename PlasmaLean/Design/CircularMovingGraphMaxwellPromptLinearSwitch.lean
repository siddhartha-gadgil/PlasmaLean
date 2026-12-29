/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCubic

/-! # The curved-sheet coefficient for a fixed switching time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open Forms Contract
open scoped Classical
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}


/-- The free response for the very same launch with a linearly
decreasing supporting current. No prescription of the current of
the mobile particles is part of this formula. -/
theorem layer_ramp (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) {T L : ℝ} (p : 0 < T)
    (large : 1 ≤ L) {Z : State}
    (t : ∀ᵐ x, Z x = magnetic (((v.field H-H) ∘ Dilation.back L) x)) :
    Tendsto (fun s => ‖electric (switched Z (ramp T) s)‖^2 / 2 / s^3)
      (𝓝[>] 0) (𝓝 (coefficient v H L/(3*T^2))) ∧
    Tendsto (fun s => ‖induction (switched Z (ramp T) s)‖^2 / 2 / s^3)
      (𝓝[>] 0) (𝓝 (coefficient v H L/(3*T^2))) := by
  have h := ramp_cubic (magnetic_parity t) (scaled_deficit u large t) p
  rwa [show 2 * coefficient v H L/(6*T^2) = coefficient v H L/(3*T^2) by ring] at h

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
