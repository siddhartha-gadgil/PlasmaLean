/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartFrame

/-! # An observed prefix filtration hiding both future clock and future motion -/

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

/-- A permissible reading at a new visit. Even at a fixed candidate
time it sees only the earlier visits and the current kinetic past. -/
structure Readable (r : Arc) (j : I) (E : Set Visit) : Prop extends Observed j.val E where
  section_meas : ∀ w : ℝ, j.val ≤ w → MeasurableSet[Tags.past Run j]
    ((fun z => frame r (z,w)) ⁻¹' E)

@[instance_reducible] def kineticPast (r : Arc) (j : I) : MeasurableSpace Run where
  MeasurableSet' T := MeasurableSet T ∧ ∃ E, Readable r j E ∧ reads r j.val T E
  measurableSet_empty :=
    ⟨MeasurableSet.empty,∅,⟨⟨MeasurableSet.empty,fun _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ => @MeasurableSet.empty _ (Tags.past Run j)⟩,fun _ _ _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := by
    obtain ⟨m,E,e,k⟩ := h
    exact ⟨m.compl,Eᶜ,⟨⟨e.meas.compl,fun b z t v a d => not_congr (e.causal b z t v a d)⟩,
      fun w j => (e.section_meas w j).compl⟩,fun h c n l j => not_congr (k h c n l j)⟩
  measurableSet_iUnion f h := by
    choose E e k using fun n => (h n).2
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,⋃ n, E n,
      ⟨⟨MeasurableSet.iUnion fun n => (e n).meas,?_⟩,?_⟩,?_⟩
    · intro b z t v a d
      simp only [mem_iUnion]
      exact exists_congr fun n => (e n).causal b z t v a d
    · intro w l
      rw [preimage_iUnion]
      exact MeasurableSet.iUnion fun n => (e n).section_meas w l
    intro h c n l j
    simp only [mem_iUnion]
    exact exists_congr fun i => k i h c n l j

def kineticHistory (r : Arc) : Filtration I (inferInstance : MeasurableSpace Run) where
  seq := kineticPast r
  mono' s v i _ h := by
    obtain ⟨m,E,e,k⟩ := h
    have b : s.val ≤ v.val := i
    exact ⟨m,E,⟨⟨e.meas,fun z t w u j l => e.causal z t w u (b.trans j) (b.trans l)⟩,
      fun w j => (Tags.past Run).mono i _ (e.section_meas w (b.trans j))⟩,
      fun h c n a j => k h c n a (b.trans j)⟩
  le' _ _ h := h.1

theorem kinetic_le (r : Arc) (j : I) : kineticHistory r j ≤ pulseHistory r j := by
  rintro T ⟨m,E,e,k⟩
  exact ⟨m,E,e.toObserved,k⟩

theorem Complete.kinetic_rate (q : Complete D y i a J F U r Q)
    (e : MeasurableSet[kineticHistory r j] T) (k : I) :
    Q (T ∩ finish ⁻¹' Ico j.val k.val) =
      ∫⁻ x in T, ∫⁻ t in Ico j.val k.val, intensity a x t ∂labTime ∂Q :=
  q.rate_law (s:=j.val) (kinetic_le r j _ e) k.property.2
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
