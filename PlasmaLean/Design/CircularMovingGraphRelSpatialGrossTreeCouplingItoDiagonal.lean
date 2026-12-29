/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoConvergence

/-! # One almost surely uniform subsequence for countably many processes -/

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

theorem diagonal_selection {H : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, H k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, H k (φ k) := by
  choose N a using fun k => eventually_atTop.1 (h k)
  refine ⟨fun k => k + ∑ j ∈ Finset.range (k+1), N j,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro k
    rw [Finset.sum_range_succ (n:=k+1)]
    omega
  intro k
  apply a
  change N k ≤ k + ∑ j ∈ Finset.range (k+1), N j
  rw [Finset.sum_range_succ]
  omega

/-- An outer-probability bound is sufficient. Neither the continuum
supremum nor the exceptional path events must be measurable. -/
theorem diagonal_uniform {H : ℕ → ℕ → I → Book → ℝ}
    (h : ∀ j, ∀ ε : ℝ≥0, 0 < ε →
      Tendsto (fun n => P {z | ∃ v, (ε:ℝ) < ‖H j n v z‖}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂P, ∀ j, TendstoUniformly (fun n v => H j (φ n) v z) (fun _ => 0) atTop := by
  let ε (k : ℕ) : ℝ≥0 := 1 / (k+1)
  let U (j k n : ℕ) := {z | ∃ v, (ε k:ℝ) < ‖H j n v z‖}
  have d (k : ℕ) : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k+1), P (U j k n) < 2⁻¹ ^ k :=
    (eventually_all_finset _).mpr fun j _ =>
      (h j (ε k) (by unfold ε; positivity)).eventually (gt_mem_nhds
        (pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)))))
  obtain ⟨φ,s,q⟩ := diagonal_selection d
  refine ⟨φ,s,ae_all_iff.mpr ?_⟩
  intro j
  let S (k : ℕ) := {z | j ≤ k ∧ z ∈ U j k (φ k)}
  have l : ∑' k, P (S k) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (tsum_le_tsum (g:=fun k => 2⁻¹ ^ k) ?_)
    · rw [ENNReal.tsum_geometric_two]
      norm_num
    intro k
    by_cases a : j ≤ k
    · exact (measure_mono (show S k ⊆ U j k (φ k) from fun _ x => x.2)).trans
        (q k j (Finset.mem_range.mpr (Nat.lt_succ_of_le a))).le
    simp [S,a]
  filter_upwards [ae_eventually_notMem l] with z m
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro r a
  have e : Tendsto (fun n => (ε n:ℝ)) atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  filter_upwards [m,eventually_ge_atTop j,e.eventually (gt_mem_nhds a)] with k b c f v
  rw [dist_zero_left]
  exact lt_of_le_of_lt (le_of_not_gt fun x => b ⟨c,v,x⟩) f

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
