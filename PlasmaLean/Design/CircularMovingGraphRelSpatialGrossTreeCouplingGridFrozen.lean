/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridEndpoints

/-! # The actual observed phase at creation and removal -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The initial augmented state is the true phase at the moment of
birth, and similarly the terminal state at the moment of removal.
In particular, the waiting convention induces no momentum jumps. -/
theorem frozen : ∀ᵐ z ∂P, (∀ t ∈ Icc (0:ℝ) (z first).1, travel z t = z first) ∧
    (∀ t ∈ Icc (z last).1 10, travel z t = z last) := by
  filter_upwards [p.continuous_paths,p.real_support,p.inside] with z h k v
  have c (x : State) : IsClosed (I ∩ travel z ⁻¹' {x}) :=
    h.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have a := h.2 first
  have b := h.2 last
  rw [instant_first] at a
  rw [instant_last] at b
  constructor
  · by_cases e : (0:ℝ) = (z first).1
    · intro t u
      exact (le_antisymm (u.2.trans e.symm.le) u.1).symm ▸ a
    have r : Ico (0:ℝ) (z first).1 ⊆ I ∩ travel z ⁻¹' {z first} := by
      intro t u
      have l : t ∈ I := ⟨u.1,u.2.le.trans (v first).1.2⟩
      have s := k.2.1 0 (by norm_num [I]) t l u.1
      rw [a] at s
      exact ⟨l,(s.2.resolve_right (fun m => u.2.not_ge m.1.2)).symm⟩
    have q := closure_minimal r (c _)
    rw [closure_Ico e] at q
    exact fun _ u => (q u).2
  by_cases e : (z last).1 = 10
  · intro t u
    exact (le_antisymm u.2 (e.symm.le.trans u.1)).symm ▸ b
  have r : Ioc (z last).1 10 ⊆ I ∩ travel z ⁻¹' {z last} := by
    intro t u
    have l : t ∈ I := ⟨(v last).1.1.trans u.1.le,u.2⟩
    have s := k.2.1 t l 10 (by norm_num [I]) u.2
    rw [b] at s
    exact ⟨l,s.2.resolve_right (fun m => u.1.not_ge m.2.1)⟩
  have q := closure_minimal r (c _)
  rw [closure_Ioc e] at q
  exact fun _ u => (q u).2

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
