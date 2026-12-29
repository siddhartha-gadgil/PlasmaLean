/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTelescope

/-! # Allowing null modifications within the measurable history space -/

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
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

/-- Add null modifications of kinetic observations, retaining only
events measurable on the original trajectory space. -/
@[instance_reducible] def physicalPast (r : Arc) (Q : Measure Run) (j : I) : MeasurableSpace Run where
  MeasurableSet' A := MeasurableSet A ∧ ∃ B, MeasurableSet[kineticHistory r j] B ∧ A =ᵐ[Q] B
  measurableSet_empty :=
    ⟨MeasurableSet.empty,∅,@MeasurableSet.empty _ (kineticHistory r j),ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl _ h := by
    obtain ⟨m,B,b,e⟩ := h
    exact ⟨m.compl,Bᶜ,b.compl,e.mono fun _ v => not_congr v⟩
  measurableSet_iUnion f h := by
    choose E e k using fun n => (h n).2
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,⋃ n, E n,MeasurableSet.iUnion e,?_⟩
    filter_upwards [ae_all_iff.mpr k] with z g
    simp only [mem_iUnion]
    exact exists_congr (fun n => g n)

def physicalHistory (r : Arc) (Q : Measure Run) :
    Filtration I (inferInstance : MeasurableSpace Run) where
  seq := physicalPast r Q
  mono' _ _ i _ v := by
    obtain ⟨m,B,b,e⟩ := v
    exact ⟨m,B,(kineticHistory r).mono i _ b,e⟩
  le' _ _ h := h.1

theorem history_embed (r : Arc) (Q : Measure Run) (j : I) :
    kineticHistory r j ≤ physicalHistory r Q j :=
  fun A m => ⟨(kineticHistory r).le j _ m,A,m,ae_of_all _ fun _ => Iff.rfl⟩

theorem history_version {Z : Type} [MeasurableSpace Z] {f g : Run → Z}
    (m : Measurable f) (l : Measurable[kineticHistory r j] g) (e : f =ᵐ[Q] g) :
    Measurable[physicalHistory r Q j] f := by
  intro A b
  refine ⟨m b,_,l b,?_⟩
  filter_upwards [e] with x i
  exact (show f x ∈ A ↔ g x ∈ A by rw [i])

theorem Complete.centered_observed (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) (e : j ≤ k)
    (b : MeasurableSet[physicalHistory r Q j] T) :
    (∫ h in T, correctedPhase u₁ h k.val - correctedPhase u₁ h j.val ∂Q) = 0 := by
  obtain ⟨_,A,v,h⟩ := b
  rw [Measure.restrict_congr_set h]
  exact (q.centered_phase d l e v).2
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
