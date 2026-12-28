/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridUniform

/-! # Convergence of the causal time readouts on the entire pulse -/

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

/-- Distance on observational labels is ordinary time distance. -/
theorem instant_dist (a b : Stamp) : dist (instant a) (instant b) = dist a b :=
  Rat.dist_cast a.val b.val

/-- The preceding label is at most one step behind, including both
pulse endpoints. -/
theorem preceding_gap (n : ℕ) (v : t ∈ I) :
    dist (instant (preceding n t)) t ≤ 1 / (n+1:ℝ) := by
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (preceding_le n v.1))]
  let j := ⌈t * (n+1)⌉₊
  have k : j ≤ 10*(n+1) := by
    unfold j
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right v.2 (by positivity)
  have u : j ≤ j-1+1 := by omega
  have h : (j:ℝ) ≤ ((j-1:ℕ):ℝ) + 1 := by exact_mod_cast u
  have e : t * (n+1) ≤ ((j-1:ℕ):ℝ) + 1 := (Nat.le_ceil _).trans h
  rw [preceding,tick_time ((Nat.sub_le j 1).trans k),sub_le_iff_le_add,← add_div,add_comm]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr e

/-- A common sequence of labels for all trajectory reconstructions. -/
def approach (t : ℝ) (n : ℕ) := preceding (2^n) t

/-- Each observation sequence converges to its prescribed real time. -/
theorem approach_time (v : t ∈ I) :
    Tendsto (fun n => instant (approach t n)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => preceding_gap _ v)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)))

/-- In the rational clock every sequence used in the reconstruction
is Cauchy. Its limit time need not itself be rational. -/
theorem approach_cauchy (v : t ∈ I) : CauchySeq (approach t) := by
  rw [Metric.cauchySeq_iff]
  intro ε e
  obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp (approach_time v).cauchySeq ε e
  exact ⟨N,fun m j n k => by rw [← instant_dist]; exact h m j n k⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
