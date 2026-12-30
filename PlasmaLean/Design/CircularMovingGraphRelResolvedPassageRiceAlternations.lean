/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceClock
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceOrdered

/-! # Arbitrary ordered passages and the countable mesh observable -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

structure Samples (A : Set Space) (z : Book) (N : ℕ) (t : ℕ → ℝ) : Prop where
  time : ∀ j ≤ N, t j ∈ I
  order : ∀ j < N, t j ≤ t (j+1)
  away : ∀ j ≤ N, particlePosition z (t j) ∉ frontier A

/-- All ordered samples away from the surface may be used. Repetitions
and consecutive samples on the same side contribute zero. -/
def alternations (A : Set Space) (σ : ℝ) (z : Book) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (t : ℕ → ℝ) (_ : Samples A z N t),
    ENNReal.ofReal (partialSum σ (fun j => side A z (t j)) N)

theorem sample_near (a : ContinuousOn (particlePosition z) I)
    {t : ℝ} (r : t ∈ I) (b : particlePosition z t ∉ frontier A) :
    ∀ᶠ n in atTop, side A z (prior n t) = side A z t := by
  have g := (a t r).tendsto.comp (prior_limit r)
  by_cases q : particlePosition z t ∈ closure A
  · have k : particlePosition z t ∈ interior A := by_contra fun w => b ⟨q,w⟩
    filter_upwards [g.eventually (isOpen_interior.eventually_mem k)] with n v
    change particlePosition z (prior n t) ∈ interior A at v
    rw [side,side,indicator_of_mem (interior_subset k),indicator_of_mem (interior_subset v)]
  filter_upwards [g.eventually (isClosed_closure.isOpen_compl.eventually_mem q)] with n v
  change particlePosition z (prior n t) ∉ closure A at v
  rw [side,side,indicator_of_notMem (fun y => q (subset_closure y)),
    indicator_of_notMem (fun y => v (subset_closure y))]

theorem Samples.cost {N : ℕ} {t : ℕ → ℝ} (s : Samples A z N t)
    (a : ContinuousOn (particlePosition z) I) (σ : ℝ) :
    ENNReal.ofReal (partialSum σ (fun j => side A z (t j)) N) ≤ passages A σ z := by
  have e := (Finset.range (N+1)).eventually_all.mpr fun j h =>
    sample_near a (s.time j (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
      (s.away j (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
  obtain ⟨n,g⟩ := e.exists
  let w (j : ℕ) := ⌈t j * ((n:ℝ)+1)⌉₊ - 1
  let v (j : ℕ) := side A z (instant (tick n j))
  have m (j : ℕ) (h : j < N) : w j ≤ w (j+1) := Nat.sub_le_sub_right
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right (s.order j h) (by positivity))) _
  have r : w N ≤ 10*(n+1) := by
    refine le_trans (Nat.sub_le _ _) (Nat.ceil_le.mpr ?_)
    push_cast
    exact mul_le_mul_of_nonneg_right (s.time N le_rfl).2 (by positivity)
  have l : partialSum σ (fun j => side A z (t j)) N =
      partialSum σ (fun j => v (w j)) N := by
    apply Finset.sum_congr rfl
    intro j h
    have b := Finset.mem_range.mp h
    change max (σ*(side A z (t j) - side A z (t (j+1)))) 0 =
      max (σ*(side A z (prior n (t j)) - side A z (prior n (t (j+1))))) 0
    rw [g j (Finset.mem_range.mpr (by omega)),g (j+1) (Finset.mem_range.mpr (by omega))]
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (l.trans_le (refinement σ v m r)))

theorem ordered_count (a : Cuts.Regular A) (p : Process D y i P) :
    ∀ᵐ z ∂P, ∀ σ : ℝ, passages A σ z = alternations A σ z := by
  filter_upwards [p.histories,avoid_grid a p] with z v h
  intro σ
  apply le_antisymm
  · apply iSup_le
    intro n
    let t j := instant (tick n j)
    have k : Samples A z (10*(n+1)) t :=
      ⟨fun j _ => (tick n j).property,fun _ b => instant_le.mpr (tick_step b).1,
        fun j _ => h (tick n j)⟩
    exact le_iSup_of_le (10*(n+1)) (le_iSup_of_le t (le_iSup_of_le k le_rfl))
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun k => k.cost v.1.snd.fst σ

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
