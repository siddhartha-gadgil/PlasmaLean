/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridLimit

/-! # Joint extraction on the fixed countable observation space -/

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
variable {S : Set Stamp} {A : Finset Stamp → FiniteMeasure Book}
    {B : Finset Stamp → FiniteMeasure Marked} {X : FiniteMeasure Book} {Y : FiniteMeasure Marked}

/-- Cache the Borel compatibility of this countable product when
forming the weak topology on joint phase occupation measures. -/
scoped instance markedOpens : OpensMeasurableSpace Marked := inferInstance

/-- A single filter implements refinement by finite sets, preserving
every eventually required constraint. -/
def refinement : Ultrafilter (Finset Stamp) := Ultrafilter.of atTop

/-- Every prescribed time is eventually represented. -/
theorem included (a : Stamp) : ∀ᶠ F in (refinement : Filter (Finset Stamp)), a ∈ ends F :=
  (eventually_observed a).filter_mono (Ultrafilter.of_le _)

/-- Joint convergence of a family of certified approximations,
all using the prescribed measured SI dynamics. -/
structure Refining (D : Set Space) (y : SI.System W) (i : Fin 4)
    (A : Finset Stamp → FiniteMeasure Book) (B : Finset Stamp → FiniteMeasure Marked)
    (X : FiniteMeasure Book) (Y : FiniteMeasure Marked) : Prop where
  ledger : ∀ F, Ledger D y i (ends F) (A F) (B F)
  left : Tendsto A (refinement : Filter (Finset Stamp)) (𝓝 X)
  right : Tendsto B (refinement : Filter (Finset Stamp)) (𝓝 Y)

/-- Both measures can be passed to a simultaneous weak limit. No
agreement of the transition kernels on different grids is assumed. -/
theorem refining (d : Regular D) (p : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) : ∃ A B X Y, Refining D y i A B X Y := by
  choose P Q h using finite_ledger d p b
  let A : Finset Stamp → FiniteMeasure Book := fun F => ⟨P F,(h F).finite⟩
  let B : Finset Stamp → FiniteMeasure Marked := fun F => ⟨Q F,(h F).marked⟩
  obtain ⟨X,l,_⟩ := Transition.weak_limit (U:=refinement) (μ:=A)
    (C:=(snapshot D y i 0 univ).toNNReal) (vault_compact d y i)
    (Eventually.of_forall fun F => ⟨le_of_eq (congrArg ENNReal.toNNReal (h F).mass),(h F).support⟩)
  obtain ⟨Y,r,_⟩ := Transition.weak_limit (U:=refinement) (μ:=B)
    (C:=(occupied D y i 0 10 univ).toNNReal)
    ((vault_compact d y i).prod (compact d y i 0 10))
    (Eventually.of_forall fun F =>
      ⟨le_of_eq (congrArg ENNReal.toNNReal (h F).total),(h F).marked_support⟩)
  exact ⟨A,B,X,Y,h,l,r⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
