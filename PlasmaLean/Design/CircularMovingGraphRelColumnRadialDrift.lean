/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialUniform

/-! # Drift budget for uniformly bounded smooth densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

open Flight Flight.Species Kernel.Local.Reaction

variable {P A D h Z ε K M α : ℝ} {u : ℝ → ℝ} {χ f : Y → ℝ}

theorem Control.square (d : Control A K χ u) (r : Annulus h P χ) (p : Harmonic.Profile u)
    (cf : Continuous f) (b : ∀ y, |f y| ≤ M) :
    (∫ y, Harmonic.weight χ u y * f y^2) ≤ K * M^2 := by
  have l := d.1.mul_const (M^2)
  have t (y) : Harmonic.weight χ u y * f y^2 ≤ Harmonic.weight χ u y * M^2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((b y).trans (le_abs_self _)))
      (Harmonic.weight_pos r p y)
  have k : Integrable (fun y => Harmonic.weight χ u y * f y^2) :=
    ((Harmonic.weight_smooth r p.smooth).continuous.mul (cf.pow 2)
      ).integrable_of_hasCompactSupport (Harmonic.weight_compact r _).mul_right
  apply (integral_mono k l t).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right d.2.1 (sq_nonneg _)

/-- The entire weighted drift, with no remaining cutoff integral.
Choose `A` in `uniform` using `velocity_bound`. -/
theorem Control.drift (d : Control A K χ u) (r : Annulus h P χ) (p : Harmonic.Profile u)
    (j : ∀ a, 0 ≤ a → 0 ≤ u a) (e : ℝ) (i : Fin 6) {E B : ℝ → Space}
    (m : Measurable E) (n : Measurable B) (a : ∀ z, ‖E z‖ ≤ D) (l : ∀ z, ‖B z‖ ≤ D)
    (v : max 1 (‖charges e i‖ * (D+D)) ≤ A) (pa : 0 < α)
    (cf : ContDiff ℝ ∞ f) (b : ∀ y, |f y| ≤ M) :
    |∫ y, fderiv ℝ (Harmonic.weight χ u) y (velocityField e E B i y) * f y^2| ≤
      (∫ y, dissipation α (Harmonic.weight χ u) f y)/2 +
        (2 + 27*(‖charges e i‖*D)^2*P/α/2) * (K * M^2) := by
  have i₁ := d.rim_bound j e i m n (fun y => (velocity_bound e i a l y).trans v)
    cf.continuous b
  have i₂ := d.square r p cf.continuous b
  have pp := r.bound
  have i₃ := mul_le_mul_of_nonneg_left i₂
    (show 0 ≤ 27*(‖charges e i‖*D)^2*P/α by positivity)
  apply (Harmonic.drift e i r p cf m n a l pa).2.trans
  linarith only [i₁,i₂,i₃]

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
