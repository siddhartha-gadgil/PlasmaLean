/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyCooling

/-! # One event law retaining survivors as well as thermal descendants -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


abbrev Chain := Family ⊕ Extended

def family : Chain → Family := Sum.elim id (Prod.fst ∘ Prod.snd)
def fast : Chain → Book := Prod.fst ∘ family
def parents : Chain → WithNeutron := Prod.snd ∘ family
def mark : Chain → Mark := markOf ∘ parents

theorem family_meas : Measurable family := measurable_id.sumElim measurable_snd.fst
theorem fast_meas : Measurable fast := family_meas.fst
theorem parents_meas : Measurable parents := family_meas.snd
theorem mark_meas : Measurable mark := markOf_meas.comp parents_meas

def events : Measure Chain := s₀.survivors.map Sum.inl + l.joint.map Sum.inr

theorem events_finite (q : Begun σ F U r Q) : IsFiniteMeasure l.events := by
  have := s₀.finite q
  have := l.finite
  unfold events Parents.survivors
  infer_instance

theorem family_law : MeasurePreserving family l.events s₀.joint := by
  refine ⟨family_meas,?_⟩
  rw [events,Measure.map_add _ _ family_meas,Measure.map_map family_meas measurable_inl,
    Measure.map_map family_meas measurable_inr,add_comm]
  change l.joint.map (Prod.fst ∘ Prod.snd) + s₀.survivors.map id = _
  rw [Measure.map_id,l.complete]

theorem fast_law (q : Begun σ F U r Q) : MeasurePreserving fast l.events (Q.map project) :=
  (s₀.fast q).comp l.family_law

theorem parents_law : MeasurePreserving parents l.events σ.triple :=
  (show MeasurePreserving Prod.snd s₀.joint σ.triple from
    ⟨measurable_snd,s₀.previous⟩).comp l.family_law

theorem mark_law : MeasurePreserving mark l.events (reactions D y b P w) := by
  refine ⟨mark_meas,?_⟩
  change l.events.map ((markOf ∘ Prod.snd) ∘ family) = _
  rw [← Measure.map_map (markOf_meas.comp measurable_snd) family_meas,l.family_law.map_eq,s₀.marks]

def Realized : Chain → Prop := Sum.elim
  (fun z => Encounter z ∧ (terminal z).1 = 10)
  (fun z => Contact z ∧ Cooling z)

theorem realized (q : Begun σ F U r Q) (d : Regular D) (g : Operation.Cells P M L w) :
    ∀ᵐ z ∂l.events, Realized z := by
  rw [events,ae_add_measure_iff]
  exact ⟨Timeline.left_embed.ae_map_iff.mpr (s₀.persistent q d),
    Timeline.right_embed.ae_map_iff.mpr ((l.activation q d).and (l.cooling q g))⟩

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
