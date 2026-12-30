/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBill

/-! # Predictable weighting of the active generator -/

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

/-- Read the indicator at the previous mesh point. At a grid time this is
the preceding point, so the step intervals are left-open. -/
def held (A : Set Space) (n : ℕ) (z : Book) (t : ℝ) := side A z (prior n t)

theorem held_limit (d : Cuts.Regular D) (a : Cuts.Regular A) (p : Process D y i P)
    (m : MeasurableSet A) (h : u ∈ tests y i) (j : admissible D y i u) :
    Tendsto (fun n => ∫ z, bill u (side A) (held A n) z ∂P) atTop
      (𝓝 (∫ z, bill u (side A) (side A) z ∂P)) :=
  bill_limit d p h j (fun _ => side_weight m) (prior_weight m)
    (ae_of_all _ fun _ => tendsto_const_nhds) (ae_of_all _ fun _ => tendsto_const_nhds)
    (side_limit a p)

theorem predict_eq (m : MeasurableSet A) (n : ℕ) {g : Phase → ℝ}
    (k : IntegrableOn (fun t => g (travel z t)) (lived z)) :
    integrate (held A n) g z =
      predict (side A z) (fun t => along g 0 t z) n := by
  let τ j := instant (tick n j)
  let b := fun t => held A n z t * g (travel z t)
  let c j := side A z (τ j) * (along g 0 (τ (j+1)) z - along g 0 (τ j) z)
  have w := prior_weight m n
  have h : Integrable b (volume.restrict (lived z)) :=
    k.bdd_mul (w.path z).aestronglyMeasurable (ae_of_all _ (w.norm z))
  have step (j : ℕ) (l : j ≤ 10*(n+1)) :
      (∫ t in Ioc 0 (τ j), b t ∂volume.restrict (lived z)) =
        ∑ q ∈ Finset.range j, c q := by
    induction j with
    | zero => simp [τ]
    | succ j ih =>
      have a : 0 ≤ τ j := (tick n j).property.1
      have u : τ j ≤ τ (j+1) := instant_le.mpr (tick_step (j:=j) l).1
      have q : Disjoint (Ioc 0 (τ j)) (Ioc (τ j) (τ (j+1))) :=
        Set.disjoint_left.mpr fun _ s t => t.1.not_ge s.2
      rw [← Ioc_union_Ioc_eq_Ioc a u,setIntegral_union q measurableSet_Ioc
        h.integrableOn h.integrableOn,ih (Nat.le_of_succ_le l),Finset.sum_range_succ]
      congr 1
      dsimp only [c]
      rw [along_add k a u,add_sub_cancel_left,along,← Measure.restrict_restrict
        measurableSet_Ioc,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [b,held,prior]
      rw [preceding_eq (j:=j) l ht]
  unfold integrate slab
  rw [← Measure.restrict_restrict measurableSet_Ioc]
  simpa only [τ,tick_end,c,predict] using step _ le_rfl

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
