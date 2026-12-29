/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyObserved

/-! # A causal filtration on the physical genealogy -/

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


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

/-- The incident pair and neutron history are given at launch. The
thermal branch becomes distinguishable only after conversion, and
then only its past observations are admitted. -/
@[instance_reducible] def observablePast (p : 0 < κ) (j : Duration κ) :
    MeasurableSpace Chain where
  MeasurableSet' B := MeasurableSet[history WithNeutron p j] (Sum.inl ⁻¹' B) ∧
    MeasurableSet[Tags.past Redrawn (instantAt p j)] (Sum.inr ⁻¹' B) ∧
    ∀ z : Extended, j.val ≤ endTime κ z.2.1.1 → (Sum.inr z ∈ B ↔ Sum.inl z.2.1 ∈ B)
  measurableSet_empty :=
    ⟨@MeasurableSet.empty _ (history WithNeutron p j),
      @MeasurableSet.empty _ (Tags.past Redrawn (instantAt p j)),fun _ _ => Iff.rfl⟩
  measurableSet_compl _ h :=
    ⟨h.1.compl,h.2.1.compl,fun z e => not_congr (h.2.2 z e)⟩
  measurableSet_iUnion f h := by
    simp only [preimage_iUnion,mem_iUnion]
    exact ⟨MeasurableSet.iUnion fun n => (h n).1,
      MeasurableSet.iUnion fun n => (h n).2.1,fun z e => exists_congr fun n => (h n).2.2 z e⟩

def filtration (p : 0 < κ) : Filtration (Duration κ) (inferInstance : MeasurableSpace Chain) where
  seq := observablePast p
  mono' _ _ h _ e := ⟨(history WithNeutron p).mono h _ e.1,
    (Tags.past Redrawn).mono (instant_mono p h) _ e.2.1,fun z g => e.2.2 z (le_trans h g)⟩
  le' j _ e := measurableSet_sum_iff.mpr
    ⟨(history WithNeutron p).le j _ e.1,(Tags.past Redrawn).le _ _ e.2.1⟩

theorem family_known (p : 0 < κ) (j : Duration κ) :
    @Measurable Chain Family (filtration p j) (history WithNeutron p j) family := by
  have q : Measurable[Tags.past Redrawn (instantAt p j)] (Prod.snd : Extended → Redrawn) :=
    @measurable_snd _ _ (enlargedPast (instantAt p j)) _
  intro A h
  exact ⟨h,q.fst ((history WithNeutron p).le j _ h),fun _ _ => Iff.rfl⟩

theorem parents_known (p : 0 < κ) (j : Duration κ) :
    Measurable[filtration p j] parents :=
  (previous_known p j).comp (family_known p j)

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
