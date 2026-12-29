/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoStoppedSum

/-! # Continuous martingale versions of the momentum approximations -/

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
variable {M : I → Book → ℝ} {s₀ t₀ : I}

theorem continuous_sum_paths {α : Type*} [Countable α] (E : Finset α) (M : α → I → Book → ℝ)
    (h : ∀ i, ∀ᵐ z ∂P, Continuous (fun v => M i v z)) :
    ∀ᵐ z ∂P, Continuous (fun v : I => (∑ i ∈ E, M i) v z) := by
  filter_upwards [ae_all_iff.mpr h] with z m
  simp only [Finset.sum_apply]
  exact continuous_finsetSum _ fun i _ => m i

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem ito_martingale (d : AngularGradient u G) (n : ℕ) :
    Martingale (itoSum y i G n) available P := by
  have := p.finite
  rw [ito_rolling]
  apply martingale_sum
  intro k h
  have l : meshTime n k ≤ meshTime n (k+1) :=
    instant_le.mpr (tick_step (Finset.mem_range.mp h)).1
  exact martingale_sum _ _ fun j _ => gain_martingale (p.noise_martingale j) (p.noise_square j)
    (p.predictable d _ j) l

theorem ito_continuous (G : Fin 3 → State → ℝ) (n : ℕ) :
    ∀ᵐ z ∂P, Continuous (fun v => itoSum y i G n v z) := by
  rw [ito_rolling]
  apply continuous_sum_paths
  intro k
  exact continuous_sum_paths _ _ fun j => gain_continuous (p.noise_continuous j) _ _ _

theorem error_martingale (j : u ∈ tests y i) (d : AngularGradient u G) (n : ℕ) :
    Martingale (itoError y i u G n) available P := by
  have := p.finite
  have q := p.real_martingale j
  let : OrderBot I := { bot := clockZero, bot_le := fun v => v.property.1 }
  have l : StronglyMeasurable[available ⊥] (realCorrected u clockZero) :=
    q.stronglyAdapted clockZero
  exact (q.sub (martingale_const_fun available P l (q.integrable clockZero))).sub
    (p.ito_martingale d n)

theorem error_continuous (j : u ∈ tests y i) (G : Fin 3 → State → ℝ) (n : ℕ) :
    ∀ᵐ z ∂P, Continuous (fun v => itoError y i u G n v z) := by
  filter_upwards [p.real_value j,p.ito_continuous G n] with z h k
  exact (h.2.sub continuous_const).sub k

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
