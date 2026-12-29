/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftAngular

/-! # Continuous normalized angular drivers on the measured phase histories -/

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

/-- Normalized angular martingales obtained by stochastic integration
of the continuous partial inverse against the actual momentum noise.
Their covariance is the tangent projection on live, scattering phases.
The independent complement needed for a full Brownian driver is absent. -/
structure TangentialDriver (p : Ledger D y i univ P Q) (κ : ℝ)
    (T : Fin 3 → I → Book → ℝ) : Prop where
  rate : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3
  nonnegative : 0 ≤ κ
  row : ∀ l, Row p.physicalTime available (noise y i) (inverseRow κ l) (T l)
  mixed : ∀ l j, Covariation p.physicalTime available (T l) (noise y i j)
    (fun z => sigma y i j l z.2)
  tangent : ∀ l k, Covariation p.physicalTime available (T l) (T k)
    (fun z => tangentPart κ z.2.2.2 l k)

theorem Ledger.tangential_driver (p : Ledger D y i univ P Q) (a : 0 ≤ κ)
    (d : ∀ q : Space, y.ν i ‖q‖ = κ / ‖q‖^3) :
    ∃ T, TangentialDriver p κ T := by
  have b (q : Space) : 0 ≤ y.ν i ‖q‖ := by
    rw [d]
    positivity
  choose T h using p.angular_row κ b
  exact ⟨T,d,a,h,fun l => p.angular_mixed a d (h l),
    fun l k => p.angular_pair a d (h l) (h k)⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
