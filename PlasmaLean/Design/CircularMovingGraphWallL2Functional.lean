/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Inverse
public import PlasmaLean.Design.CircularMovingGraphAuditMollify

/-! # Gradient tests with C¹ periodic multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}
variable {U V : Plane → Plane} {w r s : Label} {E : ℝ}

/-- Test a single angular flux using the derivative of a scalar label.
Only the test, never the height, is differentiated. -/
def response (U : Plane → Plane) (f w : Label) :=
  ∫ q, f q * fderiv ℝ w q (U q) ∂cellMeasure

def Tests (i j : CurvedFace) (U : Plane → Plane) (f : Label) (E : ℝ) : Prop :=
  ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
    (∀ q, u (j.toTestFace.map q) = 0) →
    response U f (u ∘ i.toTestFace.map) ^ 2 ≤ E * dirichlet u

theorem test_int (h : Square f) (cu : Continuous U) (cw : ContDiff ℝ 1 w) :
    Integrable (fun q => f q * fderiv ℝ w q (U q)) cellMeasure :=
  mul_int h ((cw.continuous_fderiv one_ne_zero).clm_apply cu)

theorem response_mul (h : Square f) (cu : Continuous U)
    (cr : ContDiff ℝ 1 r) (cw : ContDiff ℝ 1 w) :
    response U f (r*w) =
      (∫ q, f q * fderiv ℝ w q (U q) * r q ∂cellMeasure) +
      (∫ q, f q * w q * fderiv ℝ r q (U q) ∂cellMeasure) := by
  have a := mul_mem h ((cw.continuous_fderiv one_ne_zero).clm_apply cu)
  rw [response,← integral_add (mul_int a cr.continuous)
    (test_int (mul_mem h cw.continuous) cu cr)]
  apply integral_congr_ae
  filter_upwards with q
  rw [fderiv_mul (cr.differentiable one_ne_zero q) (cw.differentiable one_ne_zero q)]
  change f q * (r q * fderiv ℝ w q (U q) + w q * fderiv ℝ r q (U q)) = _
  ring

/-- Continuity of the pairing with a square-integrable label under
uniform convergence of scalar multipliers. -/
theorem multiply_limit {r : Label} {g : ℕ → Label} {δ : ℕ → ℝ} (h : Square f)
    (c : Continuous r) (d : ∀ n, Continuous (g n))
    (lim : Tendsto δ atTop (𝓝 0)) (le : ∀ n, δ n ≤ 1)
    {a : Label} (ca : Continuous a) (p : ∀ q, 0 ≤ a q)
    (bd : ∀ n q, ‖r q - g n q‖ ≤ δ n * a q) :
    Tendsto (fun n => ∫ q, f q * g n q ∂cellMeasure) atTop (𝓝 (∫ q, f q * r q ∂cellMeasure)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun q => ‖f q‖ * (‖r q‖ + a q))
    (fun n => (mul_int h (d n)).aestronglyMeasurable)
    (mul_int h.norm (c.norm.add ca)) ?_ ?_
  · intro n
    filter_upwards with q
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e := (bd n q).trans (mul_le_of_le_one_left (p q) (le n))
    linarith only [e,norm_sub_norm_le (g n q) (r q),norm_sub_rev (r q) (g n q)]
  filter_upwards with q
  apply tendsto_const_nhds.mul
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have b := lim.mul_const (a q)
  rw [zero_mul] at b
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [norm_sub_rev]; exact bd n q) b

theorem response_limit (h : Square f) (cu : Continuous U)
    (cr : ContDiff ℝ 1 r) (cw : ContDiff ℝ 1 w) {g : ℕ → Label}
    (d : ∀ n, ContDiff ℝ 1 (g n))
    {δ : ℕ → ℝ} (lim : Tendsto δ atTop (𝓝 0)) (le : ∀ n, δ n ≤ 1)
    (bd : ∀ n q, ‖r q - g n q‖ ≤ δ n ∧ ‖fderiv ℝ r q - fderiv ℝ (g n) q‖ ≤ δ n) :
    Tendsto (fun n => response U f (g n*w)) atTop (𝓝 (response U f (r*w))) := by
  simp_rw [fun n => response_mul h cu (d n) cw,response_mul h cu cr cw]
  apply Tendsto.add
  · apply multiply_limit (mul_mem h ((cw.continuous_fderiv one_ne_zero).clm_apply cu))
      cr.continuous (fun n => (d n).continuous) lim le (continuous_const (y:=(1:ℝ)))
      (fun _ => zero_le_one)
    exact fun n q => by simpa only [mul_one] using (bd n q).1
  apply multiply_limit (mul_mem h cw.continuous)
    ((cr.continuous_fderiv one_ne_zero).clm_apply cu)
    (fun n => ((d n).continuous_fderiv one_ne_zero).clm_apply cu) lim le cu.norm
    (fun _ => norm_nonneg _)
  intro n q
  exact ((fderiv ℝ r q - fderiv ℝ (g n) q).le_opNorm (U q)).trans
    (mul_le_mul_of_nonneg_right (bd n q).2 (norm_nonneg _))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
