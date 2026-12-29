/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitFatou

/-! # Disintegrating an active phase snapshot at every time -/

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
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ}

theorem snapshot (y : SI.System W) (i : Fin 4) (D : Set Space) (t : ℝ)
    {f : Gross.Tree.Kinetic.State → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ s, f s ∂Gross.Tree.Kinetic.sample D y i t) =
      ∫⁻ x in D, ∫⁻ p, f (t,x,p) ∂SI.phase (y.u i) t x := by
  have j : Measurable (Prod.mk t : Gross.Tree.PairSpace → Gross.Tree.Kinetic.State) :=
    measurable_const.prodMk measurable_id
  have e := (Gross.Tree.density_meas y i (h:=1) contDiff_const t).ennreal_ofReal
  have l : IsFiniteMeasure (PhaseMoment.cap (y.u i).R) := by
    unfold PhaseMoment.cap
    exact isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have h : Measurable (fun z : Gross.Tree.PairSpace => f (t,z)) := m.comp j
  rw [Gross.Tree.Kinetic.sample,lintegral_map m j,Gross.Tree.phaseStock,
    lintegral_withDensity_eq_lintegral_mul _ e h,Gross.Tree.phaseBox,
    lintegral_prod _ (e.mul h).aemeasurable]
  apply lintegral_congr
  intro x
  have p : Measurable (fun z => (y.u i).f t x z) :=
    (y.u i).density.comp ((measurable_const (a:=(t,x))).prodMk measurable_id)
  have g : Measurable (fun z : Space => f (t,x,z)) := h.comp measurable_prodMk_left
  rw [SI.phase,lintegral_withDensity_eq_lintegral_mul _ p.ennreal_ofReal g]
  simp [Gross.Tree.density,Cuts.part]

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
