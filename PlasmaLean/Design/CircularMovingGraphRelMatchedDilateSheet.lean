/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDilateVolume

/-! # Surface area and current scale with different powers of length -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {r R L a b M : ℝ}
variable {I O : Set Space} {x y : Space} {μ : Measure Space} {V : Space → Space}

/-- Surface area scales by `L²`. The spatial mollifier scales by
`L⁻³`, so the resulting current in the physical kinetic equation
carries exactly one inverse length. -/
def surface (L : ℝ) (μ : Measure Space) :=
  ENNReal.ofReal (L^2) • (μ.map (L • ·))

theorem surface_ae {p : Space → Prop} (hp : MeasurableSet {x | p x})
    (q : ∀ᵐ x ∂μ, p (L • x)) : ∀ᵐ x ∂surface L μ, p x :=
  Measure.ae_smul_measure ((ae_map_iff
    (show Measurable (fun x : Space => L • x) by fun_prop).aemeasurable hp).mpr q) _

theorem surface_area (h : 0 < L) (μ : Measure Space) (x : Space) (r : ℝ) :
    (surface L μ).real (closedBall x (L*r)) = L^2 * μ.real (closedBall (L⁻¹ • x) r) := by
  have e : (fun z : Space => L • z) ⁻¹' closedBall x (L*r) = closedBall (L⁻¹ • x) r := by
    ext y
    change dist (L • y) x ≤ L*r ↔ dist y (L⁻¹ • x) ≤ r
    have b := dist_expand h y (L⁻¹ • x)
    rw [smul_inv_smul₀ h.ne'] at b
    rw [b,mul_le_mul_iff_right₀ h]
  unfold Measure.real surface
  rw [smul_apply,Measure.map_apply (by fun_prop) measurableSet_closedBall,e,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem Sheet.dilate (h : 0 < L) (d : Sheet O r M μ V) :
    Sheet (expand L O) (L*r) M (surface L μ) (fun x => V (L⁻¹ • x)) := by
  let _ := d.finite
  have m := d.measurable.comp (show Measurable (fun x : Space => L⁻¹ • x) by fun_prop)
  refine ⟨d.positive,?_,m,?_,?_,?_⟩
  · unfold surface
    constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · apply surface_ae (p:=fun x => x ∈ closure (expand L O)) isClosed_closure.measurableSet
    rw [expand_closure h]
    exact d.support.mono fun _ b => (expand_mem h).mpr b
  · apply surface_ae (measurableSet_le m.norm measurable_const)
    simpa only [Function.comp_apply,inv_smul_smul₀ h.ne'] using d.jump
  intro x
  rw [surface_area h]
  exact (mul_le_mul_of_nonneg_left (d.area _) (sq_nonneg L)).trans_eq (by ring)

theorem current_expand (h : 0 < L) (r : ℝ) (μ : Measure Space) (m : Measurable V) (x : Space) :
    sheetCurrent (L*r) (surface L μ) (fun y => V (L⁻¹ • y)) x =
      L⁻¹ • sheetCurrent r μ V (L⁻¹ • x) := by
  have f : Measurable (fun y => density (L*r) (x-y) • V (L⁻¹ • y)) :=
    ((smooth _).continuous.measurable.comp (measurable_const.sub measurable_id)).smul
      (m.comp (by fun_prop))
  unfold sheetCurrent surface
  rw [integral_smul_measure,integral_map (by fun_prop) f.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sq_nonneg _),← integral_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [density_expand h,smul_sub,inv_smul_smul₀ h.ne',smul_smul,smul_smul]
  congr 1
  field_simp

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
