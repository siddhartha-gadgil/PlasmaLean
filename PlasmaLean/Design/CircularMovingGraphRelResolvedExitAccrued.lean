/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitPassage

/-! # The active occupation identity for arbitrary nonnegative Borel phase readings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f : Gross.Tree.Kinetic.State → ℝ≥0∞}

def accrued (f : Gross.Tree.Kinetic.State → ℝ≥0∞) (T : Set ℝ) (z : Book) :=
  ∫⁻ t in Icc (z first).1 (z last).1 ∩ T, f (travel z t)

def rate (f : Gross.Tree.Kinetic.State → ℝ≥0∞) (z : Book) (t : ℝ) : ℝ≥0∞ :=
  if t ∈ Icc (z first).1 (z last).1 then f (travel z t) else 0

theorem rate_meas (h : Measurable f) : Measurable (Function.uncurry (rate f)) := by
  have d : MeasurableSet {z : Book × ℝ | z.2 ∈ Icc (z.1 first).1 (z.1 last).1} :=
    (measurableSet_le ((measurable_pi_apply first).comp measurable_fst).fst measurable_snd).inter
     (measurableSet_le measurable_snd ((measurable_pi_apply last).comp measurable_fst).fst)
  exact (h.comp recovered_meas).ite d measurable_const

theorem accrued_eq (f : Gross.Tree.Kinetic.State → ℝ≥0∞) (T : Set ℝ) :
    accrued f T = fun z => ∫⁻ t in T, rate f z t := by
  funext z
  rw [accrued,← Measure.restrict_restrict measurableSet_Icc,← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Icc (z first).1 (z last).1 <;> simp [rate,h]

theorem accrued_meas (h : Measurable f) : Measurable (accrued f T) := by
  rw [accrued_eq]
  exact Measurable.lintegral_prod_right (rate_meas h)

theorem occupation (p : Gross.Tree.Kinetic.Process D y i P)
    (m : MeasurableSet T) (u : T ⊆ I) (h : Measurable f) :
    (∫⁻ z, accrued f T z ∂P) =
      ∫⁻ t in T, ∫⁻ s, f s ∂Gross.Tree.Kinetic.sample D y i t := by
  have := p.finite
  rw [accrued_eq,lintegral_lintegral_swap (rate_meas h).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem m] with t j
  have m₁ : MeasurableSet {z : Book | t ∈ Icc (z first).1 (z last).1} :=
    (measurableSet_le (measurable_pi_apply first).fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply last).fst)
  have m₂ : Measurable (fun z => travel z t) := recovered_meas.comp measurable_prodMk_right
  rw [← p.active t (u j),lintegral_map h m₂,← lintegral_indicator m₁]
  apply lintegral_congr
  intro z
  by_cases h : t ∈ Icc (z first).1 (z last).1 <;>
    simp only [rate,Set.indicator,mem_ofPred_eq,h,↓reduceIte]


end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
