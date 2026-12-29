/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxGate

/-! # Uniform derivative bounds for translated detector edges -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}


theorem Step.derivatives (w : Step h e g) :
    ∃ D, ∀ s, ‖deriv g s‖ ≤ D := by
  have k : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (h+e))
    intro s hs
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at hs
    exact w.stop s (lt_of_not_ge hs).le
  obtain ⟨D,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous
    (w.smooth.continuous_fderiv (by simp))
  exact ⟨D,fun s => by rw [norm_deriv_eq_norm_fderiv]; exact b s⟩

theorem Step.gate_diff (w : Step h e g) (a b : ℝ) :
    ContDiff ℝ ∞ (gate g h a b) :=
  (w.smooth.comp (contDiff_id.sub contDiff_const)).mul
    (w.smooth.comp (contDiff_id.sub contDiff_const))

theorem Step.uniform (w : Step h e g) (l : h+e ≤ H) :
    ∀ᶠ Λ : ℝ in atTop, ∀ a b : ℝ, |a| ≤ h → |b| ≤ h →
      Band H 1 Λ (gate g h a b) := by
  obtain ⟨D,k⟩ := w.derivatives
  filter_upwards [eventually_ge_atTop (D+D)] with Λ q a b x y
  refine ⟨w.gate_diff a b,?_,?_,?_⟩
  · intro s hs
    apply w.vanish
    have m := abs_le.mp x
    have n := abs_le.mp y
    rcases le_abs.mp hs with r|r
    · right; linarith
    · left; linarith
  · intro s
    rw [Real.norm_eq_abs,abs_of_nonneg (w.range_gate _ _ _).1]
    exact (w.range_gate _ _ _).2
  intro s
  have j (x : ℝ) : HasDerivAt (fun t => g (t-x)) (deriv g (s-x)) s := by
    have u := ((w.smooth.differentiable (by simp) (s-x)).hasDerivAt).comp s
      ((hasDerivAt_id' s).sub_const x)
    rw [mul_one] at u
    exact u
  have z : HasDerivAt (gate g h a b)
      (deriv g (s-(a+h))*g (s-(b-h))+g (s-(a+h))*deriv g (s-(b-h))) s :=
    (j (a+h)).mul (j (b-h))
  have u (s : ℝ) : ‖g s‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (w.range _).1]
    exact (w.range _).2
  rw [← norm_deriv_eq_norm_fderiv,z.deriv,one_mul]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans q)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (u _)).trans (k _)
  rw [norm_mul,mul_comm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (u _)).trans (k _)

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
