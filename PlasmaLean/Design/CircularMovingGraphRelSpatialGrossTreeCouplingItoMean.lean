/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoSum

/-! # Uniform mean-square convergence of kinetic stochastic sums -/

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

/-- Centered test martingale minus the mesh stochastic sum of its
momentum derivative against the coordinate noise. -/
def itoError (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (G : Fin 3 → State → ℝ) (n : ℕ) (v : I) :=
  increment u clockZero v - itoSum y i G n v

theorem Ledger.ito_mean (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : I, (∫ z, itoError y i u G n v z ^ 2 ∂P) < ε := by
  filter_upwards [(p.residual_limit m b j d).eventually (gt_mem_nhds a)] with n h v
  rw [itoError,(p.ito_isometry m b j d n v).isometry]
  exact lt_of_le_of_lt (setIntegral_le_integral (p.residual_int m b j d n)
    (Eventually.of_forall (energy_nonneg _))) h

theorem Ledger.ito_two (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) (n : ℕ) (v : I) :
    MemLp (itoSum y i G n v) 2 P := by
  have a := (p.increment_two j clockZero v).sub (p.ito_isometry m b j d n v).square
  rwa [sub_sub_cancel] at a

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
