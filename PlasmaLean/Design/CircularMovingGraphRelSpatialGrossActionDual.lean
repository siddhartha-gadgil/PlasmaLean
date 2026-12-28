/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionStrict

/-! # Finite duality for one-sided action bounds -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {m : Family} {j : Bill} {s t : Time}
variable {S : Finset Time} {ι : Type} {T : Finset ι} {l : ι → Ticket}

theorem Prices.weak (p : Prices K m j) (S : Finset Time) (g : Time → Test)
    (T : Finset ι) (l : ι → Ticket) (d : ∀ i ∈ T, (l i).in_grid S) (a : S.Nonempty)
    (h : ∀ γ, 0 ≤ totalDue K S g T l γ) :
    0 ≤ (∑ i ∈ S, m i (g i)) + ∑ i ∈ T, (l i).price j := by
  have w (r : ℝ) (k : 0 < r) :
      0 ≤ (∑ i ∈ S, m i (g i)) + r * (∑ i ∈ S, m i 1) + ∑ i ∈ T, (l i).price j := by
    have q := p.strict S (fun i => g i + r • (1:Test)) T l d (by
      intro γ
      simp only [totalDue,add_apply,smul_apply,one_apply,smul_eq_mul,mul_one,
        Finset.sum_add_distrib]
      rw [add_right_comm]
      exact add_pos_of_nonneg_of_pos (h γ) (Finset.sum_pos (fun _ _ => k) a))
    simpa only [map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum] using q
  have c : Continuous (fun r : ℝ =>
      (∑ i ∈ S, m i (g i)) + r * (∑ i ∈ S, m i 1) + ∑ i ∈ T, (l i).price j) := by fun_prop
  have q : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  simpa using ge_of_tendsto (c.continuousWithinAt (x:=0) (s:=Ioi 0)) (q.mono w)

theorem Prices.dual (p : Prices K m j) (g : Time →₀ Test) (T : Finset ι) (l : ι → Ticket)
    (h : ∀ γ : ↥(paths K), 0 ≤ Clock.read K g γ + ∑ i ∈ T, (l i).value γ.val) :
    0 ≤ Clock.expect m g + ∑ i ∈ T, (l i).price j := by
  let S := insert Clock.launch (g.support ∪ T.image (fun i => (l i).a) ∪ T.image (fun i => (l i).b))
  have a : g.support ⊆ S := by intro i hi; simp [S,hi]
  have d (i) (hi : i ∈ T) : (l i).in_grid S :=
    ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))⟩
  have e : Clock.expect m g = ∑ i ∈ S, m i (g i) := by
    rw [Clock.expect,Finsupp.lsum_apply,Finsupp.sum]
    exact Finset.sum_subset a fun i _ h => by rw [Finsupp.notMem_support_iff.mp h,map_zero]
  rw [e]
  apply p.weak S g T l d (Finset.insert_nonempty _ _)
  intro γ
  have k : Clock.read K g γ = ∑ i ∈ S, g i (γ.val i) := by
    rw [Clock.read,Finsupp.lsum_apply,Finsupp.sum,sum_apply]
    refine Eq.trans ?_ (Finset.sum_subset a (f:=fun i => g i (γ.val i)) ?_)
    · rfl
    intro i _ h
    rw [Finsupp.notMem_support_iff.mp h]
    rfl
  simpa only [totalDue,k] using h γ

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
