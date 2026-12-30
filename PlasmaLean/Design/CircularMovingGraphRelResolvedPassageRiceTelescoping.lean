/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMartingale

/-! # Directional changes as a predictable sum and two endpoints -/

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

theorem decomposition (m : MeasurableSet A) (n : ℕ)
    (a : ∀ v : I, realCorrected u v z = compensatedAt u v.val z)
    (k : IntegrableOn (fun t => u.2.1 (travel z t)) (lived z)) :
    predict (side A z) (fun t => u.1 (travel z t)) n =
      centered A u n z + integrate (held A n) u.2.1 z := by
  rw [predict_eq m n k,centered,predict,predict,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [increment]
  rw [a,a]
  dsimp only [compensatedAt,sampleInstant]
  ring

theorem step_cost (d : Cuts.Regular D) (m : MeasurableSet A) (p : Process D y i P)
    (t : u ∈ tests y i) (j : admissible D y i u) (σ : ℝ) (n : ℕ) :
    ∀ᵐ z ∂P, σ * (centered A u n z - bill u (side A) (held A n) z) ≤
      changes σ (side A z) n := by
  obtain ⟨_,l,g⟩ := Maximal.regularity d t
  filter_upwards [(p.equation u t).2,(p.integrable _ l g).1,norm_test p j] with z a k v
  refine le_trans (le_of_eq ?_) (test_bound σ (side A z) (fun t => u.1 (travel z t)) n v)
  rw [by_parts,decomposition m n a.1 k,bill]
  ring

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
