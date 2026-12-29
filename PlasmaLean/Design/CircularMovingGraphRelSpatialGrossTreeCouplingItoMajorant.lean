/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoResidual

/-! # Uniform integrable bound for the squared angular error -/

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

def envelope (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (C : Fin 3 → ℝ) (l : Fin 3) (z : Marked) :=
  ‖amplitude y i u l z‖ + ∑ j, C j * ‖amplitude y i (momentumJet y i j) l z‖

theorem residual_bound (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    {C : Fin 3 → ℝ} {L : Marked → State} {z : Marked} (h : ∀ j, ‖G j (L z)‖ ≤ C j) :
    ‖energy (residual y i u G L) z‖ ≤ energy (envelope y i u C) z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _),energy_eq,energy_eq]
  apply Finset.sum_le_sum
  intro l _
  have e : ‖residual y i u G L l z‖ ≤ envelope y i u C l z := by
    apply (norm_sub_le ..).trans
    apply add_le_add le_rfl
    apply (norm_sum_le ..).trans
    exact Finset.sum_le_sum fun k _ => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
  simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) e 2

theorem Ledger.envelope_int (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (C : Fin 3 → ℝ) :
    Integrable (energy (envelope y i u C)) Q := by
  have e (l : Fin 3) : MemLp (envelope y i u C l) 2 Q := by
    have k (a : Fin 3) := (p.amplitude_two m b (momentum_test y i a) l).norm.const_mul (C a)
    exact (p.amplitude_two m b j l).norm.add (memLp_finsetSum Finset.univ fun a _ => k a)
  change Integrable (fun z => energy (envelope y i u C) z) Q
  simp only [energy_eq]
  exact integrable_finsetSum Finset.univ fun l _ => (e l).integrable_sq

theorem Ledger.residual_major (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) :
    ∃ g : Marked → ℝ, Integrable g Q ∧
      ∀ᵐ z ∂Q, ∀ n : ℕ, ‖energy (residual y i u G (leftMark n)) z‖ ≤ g z := by
  choose C k using fun a =>
    (compact p.regular y i 0 10).exists_bound_of_continuousOn (d.continuous a).continuousOn
  refine ⟨_,p.envelope_int m b j C,?_⟩
  filter_upwards [p.lift p.real_support] with z e n
  exact residual_bound y i u fun a => k a _ (e.1 _ (preceding n z.2.1).property)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
