/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedEntries

/-! # The full time census of tagged particles by their region of origin -/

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

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


def inRegion (κ : ℝ) (A : Set Space) := {z | (inlet κ z).2.1 ∈ A}

def living (κ t : ℝ) := {z | t ∈ life κ z}

def leftBefore (κ t : ℝ) := {z | endTime κ z < t}

theorem region_meas (κ : ℝ) {A : Set Space} (m : MeasurableSet A) :
    MeasurableSet (inRegion κ A) :=
  (inlet_meas κ).snd.fst m

theorem leftBefore_meas (κ t : ℝ) : MeasurableSet (leftBefore κ t) :=
  measurableSet_lt (endTime_meas κ) measurable_const

theorem living_meas (κ t : ℝ) : MeasurableSet (living κ t) :=
  (measurableSet_le (launch_meas κ) measurable_const).inter
    (measurableSet_le measurable_const (endTime_meas κ))

theorem admitted_meas (κ t : ℝ) {A : Set Space} (m : MeasurableSet A) :
    MeasurableSet (admitted κ t A) :=
  ((launch_meas κ) measurableSet_Ioc).inter (region_meas κ m)

theorem partition (q : Complete D y i a J F U r Q) (p : 0 < κ) (t : ℝ) :
    launch κ ⁻¹' Ioc 0 t =ᵐ[law κ Q] living κ t ∪ leftBefore κ t := by
  filter_upwards [motion q p] with z d
  change (0 < launch κ z ∧ launch κ z ≤ t) ↔
    (launch κ z ≤ t ∧ t ≤ endTime κ z) ∨ endTime κ z < t
  refine ⟨fun h => ?_,fun e => ⟨d.clock.1,?_⟩⟩
  · rcases le_or_gt t (endTime κ z) with l|l
    · exact Or.inl ⟨h.2,l⟩
    exact Or.inr l
  exact e.elim And.left fun h => (d.clock.2.1.trans h).le

theorem live_disjoint (κ t : ℝ) : Disjoint (living κ t) (leftBefore κ t) :=
  disjoint_left.mpr fun _ e b => e.2.not_gt b

theorem census_at_origin (q : Complete D y i a J F U r Q) (p : 0 < κ)
    {A : Set Space} (m : MeasurableSet A) (t : ℝ) :
    (law κ Q).real (admitted κ t A) =
      (law κ Q).real (living κ t ∩ inRegion κ A) +
      (law κ Q).real (leftBefore κ t ∩ inRegion κ A) := by
  have := q.joined.finite
  have : IsFiniteMeasure (law κ Q) := by unfold law population; infer_instance
  have v : admitted κ t A =ᵐ[law κ Q] (living κ t ∪ leftBefore κ t) ∩ inRegion κ A :=
    (partition q p t).mono fun _ h => and_congr h Iff.rfl
  rw [measureReal_congr v,union_inter_distrib_right]
  exact measureReal_union ((live_disjoint κ t).mono inter_subset_left inter_subset_left)
    ((leftBefore_meas κ t).inter (region_meas κ m))

theorem full_admission {A : Set Space} (m : MeasurableSet A)
    [IsFiniteMeasure μ₀] (e : μ₀.real (admitted κ (κ*10) A) = μ₀.real univ) (t : ℝ) :
    admitted κ t A =ᵐ[μ₀] launch κ ⁻¹' Ioc 0 t := by
  have l : ∀ᵐ z ∂μ₀, z ∈ admitted κ (κ*10) A := by
    rw [ae_iff]
    change μ₀ (admitted κ (κ*10) A)ᶜ = 0
    rw [← measureReal_eq_zero_iff,measureReal_compl (admitted_meas _ _ m),e,sub_self]
  exact l.mono fun _ h => ⟨And.left,fun k => ⟨k,h.2⟩⟩

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
