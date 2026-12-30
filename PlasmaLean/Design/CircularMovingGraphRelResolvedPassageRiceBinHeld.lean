/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageTarget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateSeen

/-! # Restricting a held trajectory to a physical interval -/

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

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {A : Set Space}

variable {s Δ : ℝ} {a b : I}
namespace Bin

structure Held (z : Book) : Prop where
  order : (z first).1 ≤ (z last).1
  continuous : ContinuousOn (travel z) I
  enter : ∀ t ∈ I, t ≤ (z first).1 → travel z t = z first
  leave : ∀ t ∈ I, (z last).1 ≤ t → travel z t = z last
  clock : ∀ t ∈ lived z, (travel z t).1 = t

theorem held (p : Process D y i P) : ∀ᵐ z ∂P, Held z := by
  filter_upwards [p.histories] with z h
  obtain ⟨c,a,o,j,k,b,f,g⟩ := h
  refine ⟨o,c,fun t r l => j t ⟨r.1,l⟩,fun t r l => k t ⟨l,r.2⟩,?_⟩
  intro t m
  have e : (z first).1 ∈ I := by rw [← a first]; exact (b _ first.property).1
  have l : (z last).1 ∈ I := by rw [← a last]; exact (b _ last.property).1
  have w := g t (Icc_subset_Icc e.1 l.2 (Ioc_subset_Icc_self m))
  rw [w,min_eq_left m.2,max_eq_right m.1.le]

theorem Held.all (q : Held z) {r : Phase → Prop} (h : Throughout z r) :
    ∀ t ∈ I, r (travel z t) := by
  intro t ht
  by_cases b : t ≤ (z first).1
  · rw [q.enter _ ht b]
    exact h.1
  by_cases l : t ≤ (z last).1
  · exact h.2.2 t ⟨lt_of_not_ge b,l⟩
  rw [q.leave _ ht (le_of_not_ge l)]
  exact h.2.1

theorem between {t : ℝ} (m : t ∈ Icc (a:ℝ) b) : t ∈ I :=
  Icc_subset_Icc a.property.1 b.property.2 m

theorem Held.clip (q : Held z) (f : (Icc (a:ℝ) b ∩ live z).Nonempty)
    {t : ℝ} (m : t ∈ Icc (a:ℝ) b) :
    ∃ t' ∈ Icc (a:ℝ) b ∩ live z, travel z t' = travel z t := by
  obtain ⟨u,⟨h,i⟩,j,k⟩ := f
  by_cases g : t ≤ (z first).1
  · have l : (z first).1 ∈ Icc (a:ℝ) b := ⟨m.1.trans g,j.trans i⟩
    exact ⟨_,⟨l,left_mem_Icc.mpr q.order⟩,
      (q.enter _ (between l) le_rfl).trans (q.enter _ (between m) g).symm⟩
  by_cases w : t ≤ (z last).1
  · exact ⟨t,⟨m,le_of_not_ge g,w⟩,rfl⟩
  have l : (z last).1 ∈ Icc (a:ℝ) b := ⟨h.trans k,(le_of_not_ge w).trans m.2⟩
  exact ⟨_,⟨l,right_mem_Icc.mpr q.order⟩,
    (q.leave _ (between l) le_rfl).trans (q.leave _ (between m) (le_of_not_ge w)).symm⟩

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
