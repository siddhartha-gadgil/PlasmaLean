/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialEnergy

/-! # The exact pressure budget with the imposed field included -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- Kinetic pressure as measured by the trace of the corrected stress. -/
def pressure (J : Gaps u) (r : ℝ) (S : Space → Space →ₗ[ℝ] Space) (x : Space) :=
  J.pressure r x + thirdTrace (S x)

/-- The trace correction introduces no pressure outside the enlarged gas. -/
theorem pressure_integrable (p : 0 < r) (a : Correction J r M S) :
    Integrable (pressure J r S) := by
  have c : Continuous (pressure J r S) := by
    refine (pressure_smooth J p).continuous.add ?_
    simp only [thirdTrace]
    exact (continuous_finsetSum _ (fun i _ => (a.smooth (frame i)).continuous.inner
      continuous_const)).div_const 3
  have cp : IsCompact (cthickening r (outsideRegion v)) := by
    rw [← cthickening_closure]
    exact v.v.dom.co.cthickening
  apply c.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact cp ?_
  intro x h
  by_contra z
  have eq (e : Space) : S x e = 0 := by
    have l := norm_of_diag (a.symmetric x) (a.bound x) e
    rw [no_pressure J p z,mul_zero,zero_mul] at l
    exact norm_eq_zero.mp (le_antisymm l (norm_nonneg _))
  exact h (by simp [pressure,no_pressure J p z,thirdTrace,eq])

theorem stepped_integrable (v : Device τ β) : Integrable (v.v.pressure 32 28.8) := by
  have a : IntegrableOn (fun _ => (32:ℝ)) (inside v) volume :=
    integrableOn_const ((measure_mono subset_closure).trans_lt v.v.dom.ci.measure_lt_top).ne
  have b : IntegrableOn (fun _ => (28.8:ℝ)) (outsideRegion v \ inside v) volume :=
    integrableOn_const ((measure_mono (sdiff_subset.trans subset_closure)).trans_lt
      v.v.dom.co.measure_lt_top).ne
  have i := v.v.dom.oi.measurableSet
  apply ((a.integrable_indicator i).add (b.integrable_indicator
    (v.v.dom.oo.measurableSet.diff i))).congr
  filter_upwards with x
  by_cases z : x ∈ inside v
  · unfold inside at z
    simp [inside,outsideRegion,TraceVacuum.pressure,z]
  by_cases w : x ∈ outsideRegion v <;>
    simp [inside,outsideRegion,TraceVacuum.pressure] at z w ⊢ <;> simp [z,w]

/-- Exact integrated pressure. The magnetic term here uses the total
field on both sides, before and after smoothing the self-field. -/
theorem total (p : 0 < r) (a : Correction J r M S)
    (sub : cthickening r (outsideRegion v) ⊆ v.W)
    (d : ∀ x ∈ v.W, ∀ e, fieldDiv (LaunchStress.corrected J r S e) x = 0) :
    (∫ x, pressure J r S x) = 32 * Stability.pulseVolume v.v +
      ((∫ x, ‖v.v.field v.H x‖^2) - (∫ x, ‖Residual.field v r x‖^2)) / 6 := by
  have h := trace_balance p a sub d
  have f : MemLp (v.v.field v.H) 2 volume := by
    simpa only [selfField,sub_add_cancel] using (self_mem v).add (winding_mem v)
  have g : MemLp (Residual.field v r) 2 volume := (mixing v p).1.add (winding_mem v)
  have i := pressure_integrable p a
  have k : Integrable (fun x => 3 * (pressure J r S x - v.v.pressure 32 28.8 x)) :=
    (i.sub (stepped_integrable v)).const_mul 3
  have n : Integrable (fun x => (‖Residual.field v r x‖^2 - ‖v.v.field v.H x‖^2)/2) :=
    (g.norm.integrable_sq.sub f.norm.integrable_sq).div_const (2:ℝ)
  change (∫ x, 3 * (pressure J r S x - v.v.pressure 32 28.8 x) +
        (‖Residual.field v r x‖^2 - ‖v.v.field v.H x‖^2)/2) = 0 at h
  rw [integral_add k n, integral_const_mul,integral_sub i (stepped_integrable v),
    integral_div,integral_sub g.norm.integrable_sq f.norm.integrable_sq,
    v.v.step_integral] at h
  unfold Stability.pulseVolume
  linarith only [h]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
