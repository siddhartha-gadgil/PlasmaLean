/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSample
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceApprox

/-! # Variation of a spatial test on the entire active lifetime -/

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

variable {g : Phase → ℝ} {f : Space → ℝ}

theorem interval_bound (h : IntegrableOn (fun t => g (travel z t)) (lived z))
    (r s : ℝ) : max (-along g r s z) 0 ≤ along (Maximal.gain (-g)) r s z := by
  unfold along
  have m : IntegrableOn (fun t => Maximal.gain (-g) (travel z t)) (lived z) :=
    h.neg.pos_part
  refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
  rw [← integral_neg]
  exact integral_mono (h.neg.mono_set inter_subset_right)
    (m.mono_set inter_subset_right) (fun _ => le_max_left _ _)

theorem variation (h : IntegrableOn (fun t => g (travel z t)) (lived z))
    {v : ℝ → ℝ} (m : ∀ r ∈ I, ∀ s ∈ I, r ≤ s → v s - v r = along g r s z)
    (n : ℕ) :
    changes 1 v n ≤ along (Maximal.gain (-g)) 0 10 z := by
  have k : IntegrableOn (fun t => Maximal.gain (-g) (travel z t)) (lived z) :=
    h.neg.pos_part
  let u j := instant (tick n j)
  have w (l : ℕ) (r : l ≤ 10*(n+1)) :
      (∑ j ∈ Finset.range l, max ((1:ℝ) * (v (u j)-v (u (j+1)))) 0) ≤
        along (Maximal.gain (-g)) 0 (u l) z := by
    induction l with
    | zero => simp [u,along]
    | succ j ih =>
      have a : 0 ≤ u j := (tick n j).property.1
      have b : u j ≤ u (j+1) := instant_le.mpr (tick_step (j:=j) r).1
      rw [Finset.sum_range_succ,along_add k a b]
      refine add_le_add (ih (Nat.le_of_succ_le r)) ?_
      rw [one_mul,← neg_sub,m (u j) (tick n j).property (u (j+1)) (tick n (j+1)).property b]
      exact interval_bound h _ _
  simpa only [changes,u,tick_end] using w _ le_rfl

theorem crossing_bound (p : Dynamics D y i P) (h : ContDiff ℝ ∞ f) :
    ∀ᵐ z ∂P, ∀ n : ℕ, changes 1 (fun t => f (particlePosition z t)) n ≤
      along (Maximal.gain (-(scalar i f).2.1)) 0 10 z := by
  have a : ∀ s, Jet.bracket (frequency y i) (scalar i f) (scalar i f) s = 0 := by
    simp [Jet.bracket,scalar]
  filter_upwards [p.deterministic _ (scalar_mem _ _ h) a] with z j
  exact variation j.1 j.2

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
