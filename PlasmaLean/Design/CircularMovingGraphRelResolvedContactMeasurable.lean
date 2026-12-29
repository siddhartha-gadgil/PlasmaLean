/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactCharge

/-! # Measurability of full first-exit counts and first-hit energy -/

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
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

open SurfaceExit

theorem marked_passages (g : Gross.Tree.Kinetic.Dynamics D y i P)
    (o : IsOpen A) :
    passages A I =ᵐ[P] ⋃ (q : ℚ) (s : ℚ), eligible A I q s := by
  filter_upwards [g.motion] with z p
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨a,b,m,r,l,k⟩
    have c : ContinuousOn (particlePosition z) (Icc a b) :=
      fun _ j => ((p.velocity _ (r j).1).mono (r.trans inter_subset_left)).continuousWithinAt
    obtain ⟨q,s,f,g,h,u,v⟩ := shorten o c m l k
    exact ⟨q,s,g.le,(Icc_subset_Icc f.le h.le).trans (r.trans inter_subset_right),
      (r (left_mem_Icc.mpr m)).1.1.trans f.le,h.le.trans (r (right_mem_Icc.mpr m)).1.2,u,v⟩
  rintro ⟨q,s,m⟩
  exact ⟨q,s,m.1,SurfaceExit.window m,m.2.2.2.2⟩

/-- Both observables are measurable in the completed trajectory law.
The equalities concern the full pulse and this particular surface. -/
structure Complete (P : Measure Book) (i : Fin 4) (A : Set Space) : Prop where
  measurable : NullMeasurableSet (departures A) P
  energy : AEMeasurable (exitEnergy i A) P
  count : P (departures A) = P (passages A I)
  joules : (∫⁻ z, exitEnergy i A z ∂P) = ∫⁻ z, carried i A I z ∂P

theorem complete (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (d : P (event A) = 0) (o : Cuts.Regular A) {U : Set Space}
    (u : IsOpen U) (h : closure A ⊆ U) (e : ∀ t x, x ∈ U → y.E t x = 0) :
    Complete P i A := by
  have c := departures_eq p d o
  have j := exit_eq p d o u h e
  have m : MeasurableSet (⋃ (q : ℚ) (s : ℚ), eligible A I q s) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => eligible_meas o.op
  exact ⟨m.nullMeasurableSet.congr (c.trans (marked_passages p o.op)).symm,
    (carried_meas o.op).aemeasurable.congr j.symm,measure_congr c,lintegral_congr_ae j⟩

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
