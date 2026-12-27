/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialControl

/-! # Uniform cutoff estimates for the two first-harmonic profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

variable {P A h Z ε K : ℝ} {u : ℝ → ℝ} {χ f : Y → ℝ}

/-- All normal extents and all sufficiently small inner radii share the
same constant. The two estimates use the very same cutoff. -/
theorem uniform (p : 1 ≤ P) (q : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Z h : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ Z → 0 < h → h ≤ ε^2 →
      Control A (C * (1 + log (1/ε))) (ringCut Z P h) (singular ε) ∧
      Control A (C * (1 + log (1/ε))) (ringCut Z P h) (fun r => r⁻¹) := by
  obtain ⟨c,cp,r⟩ := bound
  refine ⟨(1+2*c*A)*budget P,mul_nonneg (by positivity) (budget_nonneg _),?_⟩
  intro ε Z h pe le z l a
  have pp := zero_lt_one.trans_le p
  exact ⟨control (singular_cost pe le pp) ((weight_continuous pe).measurable.div measurable_id)
      pe le z p l a q cp r,
    control (floor_cost pe le pp) measurable_id.inv pe le z p l a q cp r⟩

/-- Target annulus [d,P], target normal interval [-Z,Z], arbitrary ε.
Taking H as small as desired exhausts the punctured momentum ball. -/
theorem cutoffs (p : 1 ≤ P) (q : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (Z d H : ℝ), 0 < d → 0 < H →
      ∃ (h : ℝ) (χ : Y → ℝ), h ≤ H ∧ Annulus h (2*P) χ ∧ (∀ y, χ y ≤ 1) ∧
        (∀ y : Y, |y.1| ≤ Z → d ≤ ‖y.2‖ → ‖y.2‖ ≤ P → χ y = 1) ∧
        Control A (C * (1 + log (1/ε))) χ (singular ε) ∧
        Control A (C * (1 + log (1/ε))) χ (fun r => r⁻¹) := by
  obtain ⟨C,c,r⟩ := uniform p q
  refine ⟨C,c,?_⟩
  intro ε pe le Z d H pd ph
  let h := min H (min (d/2) (ε^2))
  have l : 0 < h := by unfold h; positivity
  have z : 0 < max 1 Z := by positivity
  have pp := zero_lt_one.trans_le p
  have e : 2*h ≤ d := by
    have j : h ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  exact ⟨h,ringCut (max 1 Z) P h,min_le_left _ _,annulus z pp l,
    fun y => (unit_bound _ _ _ y).2,
    fun y j k v => unit z pp l y (j.trans (le_max_right _ _)) (e.trans k) v,
    r pe le (le_max_left _ _) l ((min_le_right _ _).trans (min_le_right _ _))⟩

open Flight Flight.Species Kernel.Local.Reaction

theorem Control.rim_bound (d : Control A K χ u) (j : ∀ r : ℝ, 0 ≤ r → 0 ≤ u r)
    (e : ℝ) (i : Fin 6) {E B : ℝ → Space} (m : Measurable E) (n : Measurable B)
    (a : ∀ y, ‖velocityField e E B i y‖ ≤ A)
    {M : ℝ} (cf : Continuous f) (b : ∀ y, |f y| ≤ M) :
    (∫ y, Harmonic.rim e i E B χ u f y) ≤ K * M^2 := by
  obtain ⟨fin,h⟩ := d.2.2 _ (velocity_meas e i m n) a
  have g (y) : 0 ≤ residual (velocityField e E B i) χ u y :=
    mul_nonneg (mul_nonneg (beta_pos _).le (abs_nonneg _)) (j _ (norm_nonneg _))
  have r (y) : Harmonic.rim e i E B χ u f y ≤ residual (velocityField e E B i) χ u y * M^2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((b y).trans (le_abs_self _))) (g y)
  have l := fin.mul_const (M^2)
  have k : Integrable (Harmonic.rim e i E B χ u f) :=
    l.mono' (fin.aestronglyMeasurable.mul (cf.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Harmonic.rim e i E B χ u f y from
          mul_nonneg (g y) (sq_nonneg _))]
        exact r y)
  apply (integral_mono k l r).trans
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
