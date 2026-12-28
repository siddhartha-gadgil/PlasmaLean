/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockPacket

/-! # Signed production and nonnegative endpoint measures -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


structure Rates (D : Set Space) (M : ℝ) (S : ℝ → Space → ℝ) : Prop where
  reg : Regular D
  meas : Measurable (Function.uncurry S)
  bound : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, ‖S t x‖ ≤ M

theorem Window.rates (w : Window D W A J) (h : Channel W M ρ S J) : Rates D M S :=
  ⟨w.reg,h.measurable,fun _ ht => ae_restrict_of_ae_restrict_of_subset w.sub (h.source _ ht)⟩

theorem Rates.neg (r : Rates D M S) : Rates D M (-S) := by
  refine ⟨r.reg,r.meas.neg,fun t ht => ?_⟩
  simpa only [Pi.neg_apply,norm_neg] using r.bound _ ht

theorem slab_box (d : Regular D) (ha : a ∈ I) (hb : b ∈ I) :
    ∀ᵐ z ∂slab D a b, z ∈ box D := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (box_compact d).measurableSet).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  filter_upwards [ae_restrict_mem d.op.measurableSet] with x hx
  exact ⟨Icc_subset_Icc ha.1 hb.2 (Ioc_subset_Icc_self ht),subset_closure hx⟩

theorem Rates.integrable (r : Rates D M S) (ha : a ∈ I) (hb : b ∈ I) :
    Integrable (Function.uncurry S) (slab D a b) := by
  let : IsFiniteMeasure (slab D a b) := by
    constructor
    rw [slab,Measure.prod_restrict,Measure.restrict_apply_univ,Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top r.reg.bd.measure_lt_top
  apply (integrable_const M).mono' r.meas.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le r.meas.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact r.bound t (Icc_subset_Icc ha.1 hb.2 (Ioc_subset_Icc_self ht))

theorem Rates.held (r : Rates D M S) (ha : a ∈ I) (hb : b ∈ I) :
    Held (box D) (packet D S a b) :=
  ⟨isFiniteMeasure_withDensity_ofReal (r.integrable ha hb).2,
    (slab_box r.reg ha hb).filter_mono (withDensity_absolutelyContinuous _ _).ae_le⟩

def gain (S : ℝ → Space → ℝ) (t : ℝ) (x : Space) := max (S t x) 0

variable {f : ℝ × Space → ℝ}

theorem Rates.weighted (r : Rates D M S) (ha : a ∈ I) (hb : b ∈ I) (c : Continuous f) :
    Integrable (fun z => f z * gain S z.1 z.2) (slab D a b) := by
  obtain ⟨B,k⟩ := (box_compact r.reg).exists_bound_of_continuousOn c.continuousOn
  refine (r.integrable ha hb).pos_part.bdd_mul c.aestronglyMeasurable (c:=B) ?_
  exact (slab_box r.reg ha hb).mono k

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
