/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointCut

/-! # Every measured prefix counts exactly the corresponding reactions -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

/-- Bounded, nonnegative event density integrated over a spatial cut. -/
theorem slice_rate (g : Operation.Cells P M L a) (b : Calibrated) (s : ℝ)
    {A : Set Space} (h : Regular A) :
    (∫⁻ z in A, ENNReal.ofReal (10^20 * Operation.events b P (Operation.restore a s z))) =
      ENNReal.ofReal (∫ z in A, 10^20 * Operation.events b P (Operation.restore a s z)) := by
  let m := Operation.events_meter (P:=P) (L:=L) b g.nonneg
  obtain ⟨F,c,j⟩ := m.extension
  have f : IsFiniteMeasure (volume.restrict A) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact h.bd.measure_lt_top
  have e : Measurable (fun z => 10^20 * Operation.events b P (Operation.restore a s z)) := by
    have q := g.si.meas.comp_measurable (show Measurable (fun z : Space => (s,z)) from
      measurable_prodMk_left)
    have y : (fun z => F (Operation.restore a s z)) =
        (fun z => Operation.events b P (Operation.restore a s z)) :=
      funext fun z => j _ (g.si.packed s z)
    have w : Measurable (fun z => F (Operation.restore a s z)) :=
      (c.comp_stronglyMeasurable q).measurable
    rw [y] at w
    exact measurable_const.mul w
  have p : 0 ≤ (10:ℝ)^20 := by positivity
  symm
  refine ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound e.aestronglyMeasurable (10^20 * P.rate) ?_) ?_
  · apply ae_of_all
    intro z
    have k := m.bound _ (g.si.packed s z)
    rw [Real.norm_of_nonneg (mul_nonneg p k.1)]
    exact mul_le_mul_of_nonneg_left k.2 p
  exact ae_of_all _ fun z => mul_nonneg p (m.bound _ (g.si.packed s z)).1

/-- Agreement of the recorded rate with the local measured event density
makes every cumulative observable an exact marginal of the event law. -/
theorem prefix_count (g : Operation.Cells P M L a) (h : Thermal y b P a)
    {A : Set Space} (k : Regular A) (w : A ⊆ D) (r : PulseRate 10)
    (e : ∀ s ∈ Icc (0:ℝ) 10, r.rate s =
      ∫ z in A, 10^20 * Operation.events b P (Operation.restore a s z))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    (reactions D y b P a).real (window (Ioc 0 t) A) = r.total t := by
  have sub : Ioc 0 t ⊆ Ioc (0:ℝ) 10 := Ioc_subset_Ioc_right ht.2
  have pos : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] r.rate := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change 0 ≤ r.rate s
    rw [e s (Ioc_subset_Icc_self (sub hs))]
    exact integral_nonneg fun z => mul_nonneg (by positivity)
      (Operation.event_bound b (g.si.packed s z)).1
  have r' : Integrable r.rate (volume.restrict (Ioc 0 t)) :=
    r.integrable.1.mono_set sub
  rw [Measure.real,window_count g h measurableSet_Ioc k.op.measurableSet sub w,
    PulseRate.total,intervalIntegral.integral_of_le ht.1]
  have j : 0 ≤ ∫ s in Ioc 0 t, r.rate s := integral_nonneg_of_ae pos
  conv_rhs => rw [← ENNReal.toReal_ofReal j,ofReal_integral_eq_lintegral_ofReal r' pos]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [e s (Ioc_subset_Icc_self (sub hs))]
  exact slice_rate g b s k

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
