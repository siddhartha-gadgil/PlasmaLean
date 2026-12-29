/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoMaximal

/-! # Uniform convergence of the stochastic sums in outer probability -/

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

theorem Ledger.ito_uniform (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) {ε : ℝ≥0} (a : 0 < ε) :
    Tendsto (fun n => P {z | ∃ v, (ε:ℝ) < ‖itoError y i u G n v z‖}) atTop (𝓝 0) := by
  have := p.finite
  have h : Tendsto (fun n => ∫ z, itoError y i u G n clockEnd z ^ 2 ∂P) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    exact ⟨fun _ a => Eventually.of_forall fun _ =>
      a.trans_le (integral_nonneg fun _ => sq_nonneg _),
      fun _ a => (p.ito_mean m b j d a).mono fun _ l => l clockEnd⟩
  have e : ((ε^2:ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  have g := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal h) (.inr e)
  rw [ENNReal.ofReal_zero,ENNReal.zero_div] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun _ => bot_le) (fun n => maximal_bound (p.error_martingale j d n)
      (fun v => (p.ito_isometry m b j d n v).square) (p.error_continuous j G n) a)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
