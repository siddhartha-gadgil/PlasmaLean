/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovTransport

/-! # A lower bound for the conditional variance with the right endpoint as anchor -/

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

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Replacing an increment of the observable by its compensated
increment leaves an exact nonnegative square. The drift cross term
changes the anchor of the second-moment generator from left to right. -/
theorem right_bound (j : u ∈ tests y i) (h : a ≤ b) (m : MeasurableSet[observed a] V) :
    (∫ z in Prod.fst ⁻¹' V ∩ during (instant a) (instant b),
      squareRate y i u (z.1 b) z.2 ∂Q) ≤
      (∫ z in V, corrected u b z ^ 2 ∂P) - ∫ z in V, corrected u a z ^ 2 ∂P := by
  have k := p.conditional_square j
  have v := p.change_prod j a b
  have e := k.equation a a b le_rfl h V m
  simp only [sub_self,zero_pow (by norm_num : 2 ≠ 0),integral_zero,sub_zero] at e
  have l (z : Marked) : squareRate y i u (z.1 b) z.2 =
      squareRate y i u (z.1 a) z.2 - 2 * (u.1 (z.1 b) - u.1 (z.1 a)) * u.2.1 z.2 := by
    unfold squareRate
    ring
  have d := p.event_weight (p.regularity j).2.1
    (w:=fun z => 2 * (u.1 (z b)-u.1 (z a))) v.1 (observed.le _ _ m) (instant a) (instant b)
  simp only [l]
  rw [integral_sub (k.rate a).integrableOn v.1.integrableOn,← e,d,
    ← integral_sub (k.value a b).integrableOn v.2.integrableOn,← p.variance_step j h m]
  apply integral_mono_ae ((k.value a b).sub v.2).integrableOn
    (((p.corrected_two j b).sub (p.corrected_two j a)).integrable_sq.integrableOn)
  filter_upwards [ae_restrict_of_ae (p.accrual_add j h)] with z g
  dsimp only [Pi.sub_apply,corrected]
  rw [g]
  linarith only [sq_nonneg (along u.2.1 (instant a) (instant b) z)]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
