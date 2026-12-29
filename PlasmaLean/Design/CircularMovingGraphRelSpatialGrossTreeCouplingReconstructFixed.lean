/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructTruncate

/-! # Every truncated angular coefficient stays tangent -/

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

theorem axis_tangent (q : Space) (j : Fin 3) :
    ∑ l, q l * axisVelocity l q j = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_three,axisVelocity] <;> ring

theorem clipped_fixed (a : 0 ≤ κ) (n : ℕ) (j k : Fin 3) (q : Space) :
    ∑ l, clippedSigma κ n j l q * tangentPart κ q l k = clippedSigma κ n j k q := by
  rcases a.eq_or_lt with e|e
  · subst κ
    simp [clippedSigma]
  by_cases h : q = 0
  · subst q
    simp [clippedSigma]
  have m : (∑ l, tangentPart κ q k l * axisVelocity l q j) = axisVelocity k q j := by
    rw [tangent_apply ⟨e,h⟩,axis_tangent,mul_zero,sub_zero]
  simp only [clippedSigma,mul_assoc,← Finset.mul_sum]
  congr 1
  apply Eq.trans _ m
  exact Finset.sum_congr rfl fun _ _ => by rw [tangent_symm,mul_comm]

def boundedRow (κ : ℝ) (j : Fin 3) (n : ℕ) (l : Fin 3) (z : Marked) :=
  clippedSigma κ n j l z.2.2.2

def sigmaRow (y : SI.System W) (i : Fin 4) (j l : Fin 3) (z : Marked) :=
  sigma y i j l z.2

def tangentMatrix (κ : ℝ) (j k : Fin 3) (z : Marked) := tangentPart κ z.2.2.2 j k

theorem bounded_fixed (ρ : TimeLaw P Marked) (a : 0 ≤ κ) (j : Fin 3) (n : ℕ) :
    FixedRow ρ (tangentMatrix κ) (boundedRow κ j n) :=
  fun k => Eventually.of_forall fun z => clipped_fixed a n j k z.2.2.2

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
