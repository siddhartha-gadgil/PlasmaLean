/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceDifference

/-! # Continuous traces for the actual kinetic half-plane density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

theorem strip_bound (pM : 0 ≤ M) (pb : 0 < b) (n : ℕ) {F : Space → ℝ}
    (bound : ∀ x, ‖F x‖ ≤ discarded M D n (x 0) * bell (b^2) (x 1-z)) :
    ‖∫ x in closedBall (0:Space) (R+1), F x‖ ≤ stripLoss R M D n * cost := by
  let B := closedBall (0:Cone.Tangent) (R+1)
  have m : Measurable (fun q : Cone.Tangent => discarded M D n (q 0)) :=
    (discarded_meas _ _ _).comp (show Measurable (fun q : Cone.Tangent => q 0) by fun_prop)
  have u : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ..).measure_lt_top⟩
  have j : Integrable (B.indicator (fun q => discarded M D n (q 0))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (Integrable.of_bound m.aestronglyMeasurable _
        (ae_of_all _ fun q => discarded_bound M D n (q 0)))
  have l : 0 < b^2 := by positivity
  have k := j.mul_prod ((envelope_int l).comp_sub_right z)
  rw [←integral_indicator measurableSet_closedBall,
    ←slice_preserving.integral_comp slice.measurableEmbedding]
  refine (norm_integral_le_of_norm_le k ?_).trans_eq ?_
  · filter_upwards with y
    rcases y with ⟨q,s⟩
    dsimp only
    by_cases h : slice (q,s) ∈ closedBall (0:Space) (R+1)
    · have i : q ∈ B := mem_closedBall_zero_iff.mpr
        ((slice_le _ _).trans (mem_closedBall_zero_iff.mp h))
      rw [indicator_of_mem h,indicator_of_mem i]
      refine (bound _).trans ?_
      rw [slice_zero,slice_one]
      exact mul_le_mul_of_nonneg_left (bell_envelope l _) (discarded_nonneg pM _ _ _)
    rw [indicator_of_notMem h,norm_zero]
    exact mul_nonneg (indicator_nonneg (fun _ _ => discarded_nonneg pM _ _ _) _)
      (envelope_nonneg _ _)
  rw [integral_prod_mul (g:=fun t => envelope (b^2) (t-z)),integral_indicator measurableSet_closedBall,
    integral_sub_right_eq_self,envelope_mass l]
  rfl

variable (v : FlowData f α)

theorem reading_difference (pr : 0 < R) (hR : v.P ≤ R) (pb : 0 < b)
    (pα : 0 < α i) (ht : t ∈ Icc (0:ℝ) 10) (n : ℕ) (z : ℝ) :
    |reading f i b (t,z) - readAt (meridian pr v.D i n) f α i b t z| ≤
      stripLoss R v.M v.D n * cost := by
  let σ := meridian pr v.D i n
  have eq : reading f i b (t,z) =
      ∫ x in closedBall (0:Space) (R+1), column f i t x * bell (b^2) (x 1-z) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x h
    rw [column_off v i t (fun hx => h (closedBall_subset_closedBall (by linarith : v.P ≤ R+1) hx)),
      zero_mul]
  rw [eq,readAt,paired σ v.profiles pb pα,←Real.norm_eq_abs,
    ←integral_sub (sample_int (column_int v i t) pb z).restrict
      (paired_int σ v.profiles pb pα t t z)]
  exact strip_bound v.pM pb n (fun x => pointwise_difference v pr hR pb pα ht n x z)

include v in
/-- The hard radial restriction and all momenta are allowed here. The
conclusion concerns the nonlinear solution at each positive time. -/
theorem kinetic_trace {τ : ℝ} (pt : 0 < τ) (pα : 0 < α i) :
    Approximable (window τ) (reading f i) := by
  let R := max 1 v.P
  have pr : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR : v.P ≤ R := le_max_right _ _
  apply Approximable.of_close
  intro e pe
  have j : Tendsto (fun n => stripLoss R v.M v.D n * cost) atTop (𝓝 0) := by
    simpa only [zero_mul] using (stripLoss_small R v.M v.D).mul_const cost
  obtain ⟨n,hn⟩ := (j.eventually_lt_const pe).exists
  refine ⟨_,approximate_read (meridian pr v.D i n) v pα pt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with b pb y hy
  exact (reading_difference v pr hR pb pα
    (Icc_subset_Icc_left pt.le hy.1) n y.2).trans hn.le


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
