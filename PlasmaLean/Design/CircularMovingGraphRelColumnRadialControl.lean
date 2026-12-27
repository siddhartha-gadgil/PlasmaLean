/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialCover

/-! # Normal integration against the exponentially decaying weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

variable {ε Z P h A C : ℝ} {u : ℝ → ℝ}

def envelope (P h : ℝ) (u : ℝ → ℝ) (y : Y) := beta y.1 * cover P h u y.2

def budget (P : ℝ) := (∫ z, beta z) * (outer P + surface * (9/2))

theorem budget_nonneg (P : ℝ) : 0 ≤ budget P :=
  mul_nonneg (integral_nonneg fun z => (beta_pos z).le)
    (add_nonneg (outer_nonneg _) (mul_nonneg surface_nonneg (by norm_num)))

theorem envelope_mass (d : Cost ε P u) (pe : 0 < ε) (le : ε ≤ 1) (l : 0 < h) (a : h ≤ ε^2) :
    Integrable (envelope P h u) ∧ (∫ y, envelope P h u y) ≤
      budget P * (1 + log (1/ε)) := by
  obtain ⟨i,s⟩ := cover_mass d pe le l a
  refine ⟨beta_integrable.mul_prod i,?_⟩
  unfold envelope budget
  rw [Measure.volume_eq_prod,integral_prod_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left s (integral_nonneg fun z => (beta_pos z).le)

def residual (V : Y → Y) (χ : Y → ℝ) (u : ℝ → ℝ) (y : Y) :=
  beta y.1 * |fderiv ℝ χ y (V y)| * u ‖y.2‖

theorem residual_meas {V : Y → Y} {χ : Y → ℝ} (v : Measurable V)
    (c : ContDiff ℝ ∞ χ) (m : Measurable u) :
    Measurable (residual V χ u) := by
  have g := c.continuous_fderiv (by simp)
  have t : Measurable (fun y => fderiv ℝ χ y (V y)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (g.measurable.prodMk v)
  exact ((beta_smooth.continuous.measurable.comp measurable_fst).mul (continuous_abs.measurable.comp t)).mul
    (m.comp measurable_snd.norm)

/-- Uniform bound for the mass and the absolute drift through all ends. -/
def Control (A K : ℝ) (χ : Y → ℝ) (u : ℝ → ℝ) : Prop :=
  Integrable (Harmonic.weight χ u) ∧ (∫ y, Harmonic.weight χ u y) ≤ K ∧
  ∀ V : Y → Y, Measurable V → (∀ y, ‖V y‖ ≤ A) →
    Integrable (residual V χ u) ∧ (∫ y, residual V χ u y) ≤ K

theorem control (d : Cost ε P u) (m : Measurable u) (pe : 0 < ε) (le : ε ≤ 1)
    (z : 1 ≤ Z) (p : 1 ≤ P) (l : 0 < h) (a : h ≤ ε^2) (q : 0 ≤ A)
    (c : 0 ≤ C) (r : ∀ s : ℝ, 0 < s → ∀ t, |deriv (scaled s) t| ≤ C/s) :
    Control A ((1+2*C*A)*budget P * (1 + log (1/ε))) (ringCut Z P h) u := by
  have j := annulus (zero_lt_one.trans_le z) (zero_lt_one.trans_le p) l
  have i : Integrable (Harmonic.weight (ringCut Z P h) u) :=
    (Harmonic.weight_smooth j d.profile.smooth).continuous.integrable_of_hasCompactSupport
      (Harmonic.weight_compact j _)
  obtain ⟨t,g⟩ := envelope_mass d pe le l a
  have f := log_nonneg ((one_le_div pe).mpr le)
  have B : 0 ≤ budget P * (1 + log (1/ε)) := mul_nonneg (budget_nonneg _) (by positivity)
  rw [mul_assoc]
  refine ⟨i,?_,?_⟩
  · apply (integral_mono i t ?_).trans
    · exact g.trans (le_mul_of_one_le_left B (by linarith [show 0 ≤ 2*C*A by positivity]))
    intro y
    unfold Harmonic.weight envelope
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (value_cover d p l Z y) (beta_pos _).le
  intro V v hv
  have h0 (y : Y) : 0 ≤ residual V (ringCut Z P h) u y :=
    mul_nonneg (mul_nonneg (beta_pos _).le (abs_nonneg _)) (d.pos _ (norm_nonneg _))
  have s (y : Y) : residual V (ringCut Z P h) u y ≤ 2*C*A * envelope P h u y := by
    unfold residual envelope
    rw [mul_assoc,mul_left_comm (2*C*A)]
    exact mul_le_mul_of_nonneg_left (slope_cover d z p l c r q y _ (hv y)) (beta_pos _).le
  have tr := t.const_mul (2*C*A)
  have w := tr.mono' (residual_meas v j.smooth m).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 y)]; exact s y)
  refine ⟨w,(integral_mono w tr s).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left g (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith) B)

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
