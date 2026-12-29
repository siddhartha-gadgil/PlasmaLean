/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftRow

/-! # The normalized angular stochastic integral and its mixed covariances -/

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
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

theorem inverse_diffusion (a : 0 ≤ κ) (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (l k : Fin 3) (x : State) :
    ∑ j, inverseColumn κ l j x.2.2 * diffusion y i j k x = sigma y i k l x := by
  simp only [diffusion,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,tangent_inverse a d,tangent_sigma a d]

def inverseRow (κ : ℝ) (l j : Fin 3) (z : Marked) := inverseColumn κ l j z.2.2.2

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem angular_row (κ : ℝ) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (l : Fin 3) :
    ∃ X, Row p.physicalTime available (noise y i) (inverseRow κ l) X := by
  have := p.finite
  exact row_exists (fun j => p.angular_bracket b j j)
    (fun j => p.continuous_weight ((inverse_continuous κ l j).comp continuous_snd.snd))

theorem angular_mixed {X : I → Book → ℝ}
    (a : 0 ≤ κ) (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (u : Row p.physicalTime available (noise y i) (inverseRow κ l) X) (j : Fin 3) :
    Covariation p.physicalTime available X (noise y i j) (fun z => sigma y i j l z.2) := by
  have := p.finite
  have b (q : Space) : 0 ≤ y.ν i ‖q‖ := by
    rw [d]
    positivity
  exact (u.covariation (fun k => p.angular_bracket b k j)).congr
    (Eventually.of_forall fun z => inverse_diffusion a d l j z.2)

theorem angular_pair {X Y : I → Book → ℝ}
    (a : 0 ≤ κ) (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3)
    (u : Row p.physicalTime available (noise y i) (inverseRow κ l) X)
    (v : Row p.physicalTime available (noise y i) (inverseRow κ k) Y) :
    Covariation p.physicalTime available X Y (fun z => tangentPart κ z.2.2.2 l k) := by
  have := p.finite
  exact (u.covariation (fun j => (p.angular_mixed a d v j).flip)).congr
    (Eventually.of_forall fun z => tangent_inverse a d z.2 l k)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
