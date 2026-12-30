/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageDemand

/-! # The length explored by one active history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

def live (z : Book) := Icc (z first).1 (z last).1

structure Short (ℓ : ℝ) (z : Book) : Prop where
  order : (z first).1 ≤ (z last).1
  enter : travel z (z first).1 = z first
  leave : travel z (z last).1 = z last
  cont : ContinuousOn (trace ℓ z) (live z)
  distance : ∀ s ∈ live z, ∀ t ∈ live z, dist (trace ℓ z s) (trace ℓ z t) ≤ SI.light * 10 / ℓ

variable {ℓ : ℝ}

theorem Short.throughout (a : Short ℓ z) {r : Phase → Prop}
    (j : ∀ t ∈ live z, r (travel z t)) : Throughout z r :=
  ⟨a.enter ▸ j _ (left_mem_Icc.mpr a.order),a.leave ▸ j _ (right_mem_Icc.mpr a.order),
    fun _ u => j _ (Ioc_subset_Icc_self u)⟩

theorem short (p : Process D y i P) (l : 0 < ℓ) : ∀ᵐ z ∂P, Short ℓ z := by
  filter_upwards [p.histories] with z h
  obtain ⟨c,a,o,j,k,b,f,_⟩ := h
  have x : (z first).1 ∈ I := by rw [← a first]; exact (b _ first.property).1
  have w : (z last).1 ∈ I := by rw [← a last]; exact (b _ last.property).1
  have m : live z ⊆ I := Icc_subset_Icc x.1 w.2
  refine ⟨o,j _ ⟨x.1,le_rfl⟩,k _ ⟨le_rfl,w.2⟩,(c.snd.fst.mono m).const_smul ℓ⁻¹,?_⟩
  have bound (s : ℝ) (r : s ∈ I) (t : ℝ) (q : t ∈ I) (e : s ≤ t) :
      dist (trace ℓ z t) (trace ℓ z s) ≤ SI.light * 10 / ℓ := by
    have n : ‖(travel z t).2.1 - (travel z s).2.1‖ ≤
        SI.light * ((travel z t).1 - (travel z s).1) := (f s r t q e).1.2
    have u := n.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (b s r).1.1).trans (b t q).1.2) light_pos.le)
    rw [trace,trace,particlePosition,particlePosition,dist_eq_norm,← smul_sub,
      norm_smul,Real.norm_of_nonneg (inv_pos.mpr l).le,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left u (inv_pos.mpr l).le
  intro s r t q
  rcases le_total t s with e | e
  · exact bound t (m q) s (m r) e
  exact (dist_comm _ _).trans_le (bound s (m r) t (m q) e)

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
