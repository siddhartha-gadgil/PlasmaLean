/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationSlot
public import PlasmaLean.Design.CircularMovingGraphRelDaughterVariation
public import PlasmaLean.Design.CircularMovingGraphRelReactionShell
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionNormal

/-! # Momentum smoothing of the two incident fuels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {η C B : ℝ} {f : Space → ℝ}

/-- An incident fuel before or after momentum smoothing. The two bounds are
kept separate because smoothing preserves the mass and the amplitude. -/
structure Fuel (C B : ℝ) (f : Space → ℝ) : Prop extends Population volume f where
  bound : ∀ᵐ x, ‖f x‖ ≤ C
  mass : normOne volume f ≤ B

def smear (η : ℝ) (f : Space → ℝ) (x : Space) :=
  ∫ y, f y * bump η (x-y)

theorem bump_int (p : 0 < η) : Integrable (bump η : Space → ℝ) :=
  (bump_smooth η).continuous.integrable_of_hasCompactSupport (bump_compact p)

namespace Fuel

variable (a : Fuel C B f) (p : 0 < η)
include a p

theorem smooth : ContDiff ℝ 1 (smear η f) :=
  (bump_compact p).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    a.finite.locallyIntegrable ((bump_smooth η).of_le (by simp))

theorem smear_nonneg (x : Space) : 0 ≤ smear η f x :=
  integral_nonneg_of_ae (a.nonneg.mono fun _ hy => mul_nonneg hy (bump_nonneg p _))

theorem smear_bound (x : Space) : ‖smear η f x‖ ≤ C := by
  rw [Real.norm_of_nonneg (a.smear_nonneg p x)]
  have g := (bump_int p).comp_sub_left x
  apply le_trans (integral_mono_ae (g.bdd_mul a.finite.aestronglyMeasurable a.bound)
    (g.const_mul C) (a.bound.mono fun y hy =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hy) (bump_nonneg p _)))
  rw [integral_const_mul,integral_sub_left_eq_self (bump η) volume x,bump_integral p,mul_one]

theorem smear_fuel : Fuel C B (smear η f) := by
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨⟨(a.smooth p).continuous.measurable,ae_of_all _ (a.smear_nonneg p),
    a.finite.integrable_convolution A (bump_int p)⟩,ae_of_all _ (a.smear_bound p),?_⟩
  have d : (∫ x, smear η f x) = ∫ x, f x := by
    change (∫ x, convolution f (bump η) A volume x) = _
    rw [integral_convolution A a.finite (bump_int p),bump_integral p]
    exact mul_one _
  unfold normOne
  simp_rw [Real.norm_of_nonneg (a.smear_nonneg p _)]
  rw [d]
  exact (integral_mono a.finite a.finite.norm (fun x => le_abs_self (f x))).trans a.mass

/-- Subtract any constant before differentiating. This identity controls
the gradient by translation errors alone. -/
theorem centered (c : ℝ) : smear η (fun y => f y - c) = fun x => smear η f x - c := by
  funext x
  have g := (bump_int p).comp_sub_left x
  unfold smear
  simp_rw [sub_mul]
  rw [integral_sub (g.bdd_mul a.finite.aestronglyMeasurable a.bound) (g.const_mul _),
    integral_const_mul,integral_sub_left_eq_self (bump η) volume x,bump_integral p,mul_one]

theorem smear_derivative (x : Space) :
    fderiv ℝ (smear η f) x = ∫ y, (f y-f x) • fderiv ℝ (bump η) (x-y) := by
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have d := (bump_compact (X:=Space) p).hasFDerivAt_convolution_right A
    (a.finite.locallyIntegrable.sub (locallyIntegrable_const (f x)))
    ((bump_smooth η).of_le (by simp)) x
  rw [← fderiv_sub_const (f x),← a.centered p (f x)]
  apply d.fderiv.trans
  rfl

end Fuel

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
