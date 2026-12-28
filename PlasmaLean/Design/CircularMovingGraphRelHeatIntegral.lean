/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatSource

/-! # The spatial integral of accumulated local energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

variable {D : Set Space} {B s t : ℝ} {q : ℝ → Space → ℝ}

/-- A bound on a compact region controls the spatial integral at every time. -/
theorem Source.space (h : Source D B q) (ht : t ∈ Icc (0:ℝ) 10) : Integrable (q t) := by
  have k : IntegrableOn (q t) D := IntegrableOn.of_bound h.compact.measure_lt_top
    (h.meas.comp ((measurable_const (a:=t)).prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_of_nonneg (h.bound t x).1).le.trans (h.bound t x).2)
  exact ((integrable_indicator_iff h.compact.measurableSet).mpr k).congr (h.intake_eq ht)

/-- Measurability and uniform domination justify exchanging the two integrations. -/
theorem Source.joint (h : Source D B q) (t : ℝ) :
    Integrable (Function.uncurry (intake D q))
      ((volume.restrict (Ioc (0:ℝ) t)).prod (volume : Measure Space)) := by
  have k : Integrable (D.indicator (fun _ => B)) :=
    (integrable_indicator_iff h.compact.measurableSet).mpr
      (integrableOn_const h.compact.measure_lt_top.ne)
  refine (k.comp_snd _).mono' h.intake_meas.aestronglyMeasurable ?_
  filter_upwards with z
  change ‖intake D q z.1 z.2‖ ≤ _
  by_cases i : z.2 ∈ D
  · rw [indicator_of_mem i,Real.norm_of_nonneg (h.intake_bound z.1 z.2).1]
    exact (h.intake_bound z.1 z.2).2
  rw [intake,indicator_of_notMem i,indicator_of_notMem i,norm_zero]

/-- A single spatial null set suffices for all prefixes of the time integral. -/
theorem Source.all_prefixes (h : Source D B q) :
    ∀ᵐ x, ∀ t ∈ Icc (0:ℝ) 10, gain D q t x = ∫ r in (0:ℝ)..t, q r x := by
  have j : Function.uncurry (intake D q) =ᵐ[(volume.restrict (Ioc (0:ℝ) 10)).prod
      (volume : Measure Space)] Function.uncurry q := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.intake_meas h.meas)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h.intake_eq (Ioc_subset_Icc_self hr)
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae j)]
    with x a t ht
  rw [gain,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) a)

/-- At every endpoint the total inventory equals the integrated physical power. -/
theorem Source.spatial_balance (h : Source D B q) (ht : t ∈ Icc (0:ℝ) 10) :
    Integrable (gain D q t) ∧
      (∫ x, gain D q t x) = ∫ r in (0:ℝ)..t, ∫ x, q r x := by
  have j := h.joint t
  have e : gain D q t = fun x => ∫ r in Ioc (0:ℝ) t, intake D q r x := by
    funext x
    rw [gain,intervalIntegral.integral_of_le ht.1]
  rw [e,intervalIntegral.integral_of_le ht.1]
  refine ⟨j.integral_prod_right,(integral_integral_swap j).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact integral_congr_ae (h.intake_eq ⟨hr.1.le,hr.2.trans ht.2⟩)

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
