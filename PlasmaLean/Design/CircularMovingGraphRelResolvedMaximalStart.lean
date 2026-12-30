/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalOccupation

/-! # The incoming observable at the initial clock of the stopped process -/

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
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

def start : I := ⟨0,by norm_num [I]⟩
def stop : I := ⟨10,by norm_num [I]⟩

theorem end_value (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ tests y i) :
    (∫ z, realCorrected u stop z ∂P) = ∫ s, u.1 s ∂incoming D y i 0 10 := by
  have := p.finite
  obtain ⟨v,h⟩ := p.equation u a
  have l := v.setIntegral_eq (show start ≤ stop by
    change (0:ℝ) ≤ 10
    norm_num) (s:=univ) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at l
  have b : P.map (fun z => z first) = incoming D y i 0 10 := p.entries
  rw [← l,← b,integral_map (measurable_pi_apply _).aemeasurable
    (regularity d a).1.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [h,p.histories] with z k j
  have e := j.2.1 first
  rw [instant_first] at e
  rw [k.1,compensatedAt]
  simp [start,e,Gross.Tree.Kinetic.along]

def reading (u : Gross.Transition.Jet Gross.Tree.Kinetic.State) (v : I) (z : Book) :=
  u.1 (travel z v)

theorem reading_le (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (a : u ∈ tests y i) (v : I) :
    reading u v ≤ᵐ[P] realCorrected u v + along (gain u.2.1) 0 10 := by
  have h := (regularity d a).2
  filter_upwards [(p.equation u a).2,along_le p h.1 h.2 v] with z h k
  rw [reading,Pi.add_apply,h.1,compensatedAt]
  linarith only [k]

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
