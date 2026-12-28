/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridWeight

/-! # The full conditional weak generator identity on every grid interval -/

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

variable {w : (ℕ → State) → ℝ} {C : ℝ}
namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- The measured SI weak equation is preserved on the same full history
between any earlier and later sampled indices, against every bounded
Borel observation available at the earlier time. The occupation law is
additive over adjacent windows and has the prescribed measured marginal. -/
theorem between_dynkin (g : u ∈ tests y i) (h : n ≤ m)
    (a : Measurable[observations n] w) (b : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w z * u.1 (z m) ∂H) - (∫ z, w z * u.1 (z n) ∂H) =
      ∫ z, w z.1 * u.2.1 z.2 ∂between H L n m := by
  have j := a.mono (observations.le n) le_rfl
  have e := p.weighted g h a b
  have sub (k : ℕ) : (∫ z, w z * compensated L u k z ∂H) =
      (∫ z, w z * u.1 (z k) ∂H) - ∫ z, w z * accrued L u k z ∂H := by
    simp only [compensated,mul_sub]
    rw [integral_sub ((p.reward_int g k).bdd_mul j.aestronglyMeasurable (ae_of_all _ b))
      ((p.accrued_int g k).bdd_mul j.aestronglyMeasurable (ae_of_all _ b))]
  rw [sub,sub] at e
  rw [(p.between_accrued g h j b).2]
  linarith only [e]

/-- The precise signed tensor generator can be read directly from the
coarse conditional occupation without using the auxiliary predictions. -/
theorem tensor_between (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ)
    (h : n ≤ m) (j : Measurable[observations n] w) (b : ∀ x, ‖w x‖ ≤ C) :
    (∫ z, w z * (α (z m).1 * pairRead φ ψ (z m).2) ∂H) -
      (∫ z, w z * (α (z n).1 * pairRead φ ψ (z n).2) ∂H) =
      ∫ z, w z.1 * (deriv α z.2.1 * pairRead φ ψ z.2.2 +
        α z.2.1 * generator y i φ ψ z.2.1 z.2.2) ∂between H L n m :=
  p.between_dynkin (tensor_mem y i a f g) h j b

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
