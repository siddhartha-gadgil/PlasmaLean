/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentGenerate

/-! # Finite vector densities on every time slab -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


def location (X : Y → ℝ → Space) (p : ℝ × Y) := X p.2 p.1

def pathSpeed (X : Y → ℝ → Space) (p : ℝ × Y) := deriv (X p.2) p.1

theorem slab_int [IsFiniteMeasure μ] {v : ℝ × Y → Space} (m : Measurable v)
    (k : ∀ s ∈ I, ∀ᵐ y ∂μ, ‖v (s,y)‖ ≤ M) (ht : t ∈ I) :
    Integrable v (slab μ t) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  unfold slab
  refine (integrable_const M).mono' m.aestronglyMeasurable
    ((Measure.ae_prod_iff_ae_ae (measurableSet_le m.norm measurable_const)).mpr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact k s ⟨hs.1.le,hs.2.trans ht.2⟩

theorem velocity_int (h : SpatialLaw D ρ S μ B E X) (ht : t ∈ I) :
    Integrable (pathSpeed X) (slab μ t) := by
  let := h.finite
  exact slab_int (M:=SI.light) (velocity h)
    (fun s _ => ae_of_all _ fun y => speed (h.motion y) s) ht

theorem Evolution.current_int (e : Evolution D W A M ρ S J) (ht : t ∈ I) :
    Integrable (Function.uncurry J) (slab (volume.restrict D) t) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact e.region.reg.bd.measure_lt_top⟩
  exact slab_int (M:=M) e.law.current
    (fun s hs => ae_restrict_of_ae_restrict_of_subset e.region.sub (e.law.flux s hs)) ht

theorem Evolution.probe_int (e : Evolution D W A M ρ S J) (ht : t ∈ I)
    (F : C(Space,Space)) :
    Integrable (fun p : ℝ × Space => ⟪F p.2,J p.1 p.2⟫)
      (slab (volume.restrict D) t) := by
  obtain ⟨C,k⟩ := e.region.reg.bd.isCompact_closure.exists_bound_of_continuousOn
    F.continuous.continuousOn
  have m := meas_inner (F.continuous.measurable.comp measurable_snd) e.law.current
  apply ((e.current_int ht).norm.const_mul C).mono' m.aestronglyMeasurable
  have l := ae_restrict_mem (μ:=volume) e.region.reg.op.measurableSet
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae l] with p hp
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (k _ (subset_closure hp)) (norm_nonneg _))

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
