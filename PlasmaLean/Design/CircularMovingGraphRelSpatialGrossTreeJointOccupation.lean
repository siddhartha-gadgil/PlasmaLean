/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSlice

/-! # Time integration of the live kinetic law -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


theorem full_occupation (d : Regular D) (y : SI.System W) (i : Fin 4)
    {f : State → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ z, f z ∂occupied D y i 0 10) =
      ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ z, f z ∂sample D y i t := by
  have := phase_finite d y i
  have e : Measurable (fun z => ENNReal.ofReal (plasma y i z)) :=
    (plasma_meas y i).ennreal_ofReal
  rw [occupied,weight,lintegral_withDensity_eq_lintegral_mul _ e m,box,
    lintegral_prod _ (e.mul m).aemeasurable]
  apply lintegral_congr
  intro t
  have j : Measurable (Prod.mk t : PairSpace → State) := measurable_const.prodMk measurable_id
  rw [sample,lintegral_map m j,phaseStock,
    show (fun z => ENNReal.ofReal (density y i 1 t z)) =
      (fun z => ENNReal.ofReal (plasma y i z)) ∘ Prod.mk t from by
        funext z; simp [density,plasma,part] ]
  exact (lintegral_withDensity_eq_lintegral_mul _ (e.comp j) (m.comp j)).symm

/-- A stage preserves snapshots and inserts exactly one thirtieth
of the prescribed phase-space intensity. -/
theorem crossing_rate [IsFiniteMeasure μ] (m : Measurable r) (b : ∀ x, r x ≤ 3)
    (d : Regular D) (a : ∀ t ∈ I, (μ.restrict (live t)).map (atTime t) = sample D y i t) :
    (accepted r μ).map crossing = ENNReal.ofReal (1/30) • weight (occupied D y i 0 10) r := by
  ext S s
  rw [per_stage m b s,smul_apply,smul_eq_mul,weight,withDensity_apply _ s,← lintegral_indicator s,
    full_occupation d y i (m.ennreal_ofReal.indicator s)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  rw [a t ⟨h.1.le,h.2⟩]
  rfl

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
