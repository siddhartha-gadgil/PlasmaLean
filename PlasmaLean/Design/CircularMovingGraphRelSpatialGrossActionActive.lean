/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionEvaluate

/-! # Transferring the pointwise speed bound to living histories -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

def population (μ : Measure Y) (B E : Y → ℝ) :=
  (Current.slab μ 10).restrict (living B E)

def observedAt (X : Y → ℝ → Space) (p : ℝ × Y) := (p.1,X p.2 p.1)

theorem observedAt_meas (h : SpatialLaw D ρ S μ B E X) :
    Measurable (observedAt X) := measurable_fst.prodMk h.joint

theorem finite_slab [IsFiniteMeasure μ] : IsFiniteMeasure (Current.slab μ 10) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 10)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  unfold Current.slab
  infer_instance

theorem finite_population (h : SpatialLaw D ρ S μ B E X) :
    IsFiniteMeasure (population μ B E) := by
  let := h.finite
  let := finite_slab (μ:=μ)
  unfold population
  infer_instance

theorem along_paths (h : SpatialLaw D ρ S μ B E X) {P : ℝ × Space → Prop}
    (m : MeasurableSet {z | P z}) (k : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, P (t,x)) :
    ∀ᵐ p ∂population μ B E, P (observedAt X p) := by
  let := h.finite
  have f := living_measurable h.birth h.stop
  rw [population,ae_restrict_iff' f,Current.slab]
  have q : MeasurableSet {p | p ∈ living B E → P (observedAt X p)} := by
    convert f.compl.union (m.preimage (observedAt_meas h)) using 1
    ext p
    exact imp_iff_not_or
  apply (Measure.ae_prod_iff_ae_ae q).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have v : t ∈ I := ⟨ht.1.le,ht.2⟩
  have u : ∀ᵐ x ∂stock D ρ t, P (t,x) :=
    (withDensity_absolutelyContinuous _ _).ae_le (k t v)
  rw [← occupants h v] at u
  apply (ae_restrict_iff' (present_meas h t)).mp
  exact (ae_map_iff (slice_meas h t).aemeasurable
    (m.preimage (measurable_const.prodMk measurable_id))).mp u

theorem Data.bulk_bound (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X) :
    ∀ᵐ p ∂population μ B E, ‖bulk ρ J (observedAt X p)‖ ≤ SI.light :=
  along_paths h (measurableSet_le e.bulk_meas.norm measurable_const)
    (fun _ ht => (e.causal ht).mono fun _ hx => (causal_factor hx).2)

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
