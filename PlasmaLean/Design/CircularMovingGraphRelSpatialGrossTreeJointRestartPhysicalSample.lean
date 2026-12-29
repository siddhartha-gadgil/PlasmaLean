/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalMotion
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalRecord
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteControlled

/-! # Physical fast helium in the same metered pulse -/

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

end Gross.Tree

namespace Dilute

open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Kinetic Kinetic.Joint Restart.Dilated

variable {τ b c a : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}

set_option synthInstance.maxSize 256

/-- All phase observations, the generator, the clock and the Maxwell
equations use the same sample and the same physical dilation. -/
def Sample.Helium (w : Sample d x y a α draw) : Prop :=
  ∃ ha : 0 < a, DiluteMaxwell.Equations a w.run ∧ Dilute.Equations (a^2) w.run.system ∧
  ∃ u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α,
  ∃ X U z H, Restart.Complete w.plan.E u.aSystem 3 (conversion d.a.p w.run.cells)
    ((reactions w.plan.E w.run.system d.a.p w.P w.run.cells).map
      (read Rel.Kernel.Local.alpha)) X U z H ∧
  let μ := Restart.Dilated.law (a^2) H
  let nominal := w.plan.labels.cuts.geometry.count
    (occupied (Dilation.back (SI.light*w.Λ) ⁻¹' core d.v.S d.v.w) w.plan.E)
  Martingales (pow_pos ha 2) 3 (DiluteMaxwell.electric a w.run) (DiluteMaxwell.magnetic a w.run)
    (fun s => (α 4 / s^3) / a^2) (conversion d.a.p w.run.cells) μ ∧
  μ.real univ = (a^2)^2 * (PulseEvents.count (w.observer.history w.run) 1).total 10 ∧
  0 < (a^2)^2 * ((816.98/17589)*nominal) ∧
  (a^2)^2 * ((816.98/17589)*nominal) ≤ μ.real univ ∧
  μ.map (fun z => expand (a^2) (z first)) =
    scaleCount (a^2) ((reactions w.plan.E w.run.system d.a.p w.P w.run.cells).map
      (read Rel.Kernel.Local.alpha)) ∧
  (μ.restrict {z | endTime (a^2) z < a^2*10}).map (fun z => expand (a^2) (z last)) =
    scaleCount (a^2) (slowed w.plan.E u.aSystem d.a.p w.run.cells) ∧
  (∀ᵐ z ∂μ, Restart.Dilated.Motion (a^2) w.plan.E 3 (u.aSystem.u 3).R
    (DiluteMaxwell.electric a w.run) z) ∧
  ∀ t ∈ Duration (a^2),
    (μ.restrict {z | t ∈ Icc (Restart.Dilated.launch (a^2) z) (endTime (a^2) z)}).map
      (fun z => phaseAt (a^2) z t) = liveSample (a^2) w.plan.E u.aSystem 3 t

theorem Sample.helium (w : Sample d x y a α draw) (ha : 0 < a) (pos : ∀ i, 0 ≤ α i) :
    w.Helium := by
  obtain ⟨m,l,u,X,U,z,H,q,k,e,p,h,j,b,_⟩ := w.record.diluted_alphas ha pos
  refine ⟨ha,m,l,u,X,U,z,H,q,k,e,p,h,j,b,?_,fun _ => active_density q (pow_pos ha 2)⟩
  have v := Restart.Dilated.motion q (pow_pos ha 2)
  rw [u.fields.1] at v
  exact v

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
