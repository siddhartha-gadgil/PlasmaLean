/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightWeight

/-! # Common retention window for finitely many species and cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical




variable {X : Run} {B : Space → Space} {U K W S : Set Space} {a h k R V v p L : ℝ}



theorem Retention.mono {β T t δ : ℝ} (r : Retention X U β h L T δ)
    (le : t ≤ T) : Retention X U β h L t δ := by
  obtain ⟨f,me,bd,go,av⟩ := r
  exact ⟨f,me,bd,fun y n hn => go y n (hn.trans le),av⟩

def Window (B : Space → Space) (K : Set Space) :=
  ∀ {ι : Type} [Finite ι] (U : ι → Set Space) (a β h : ι → ℝ) (δ : ℝ),
    (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ K) → (∀ i, (U i).Nonempty) →
    (∀ i, 0 < h i) → (∀ i, 0 < β i) → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ i,
      let law := fun X => Physical X (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) (a i)
      (∃ X, law X) ∧ ∀ X, law X → Retention X (U i) (β i) (h i) L (c*L^2) δ

theorem window (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W) :
    Window B K := by
  intro ι inst U a β h δ op uk ne ph pb pd
  choose C pc go using fun i => retention vac cp sub (op i) (uk i) (ne i) (a i) (ph i) (pb i) pd
  have small : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c < C i :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (pc i))
  obtain ⟨c,le,pos⟩ := (small.and self_mem_nhdsWithin).exists
  refine ⟨c,pos,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_all.mpr go] with L pl hl
  exact ⟨pl,fun i => ⟨runs_exist vac cp sub pl _,fun X phys =>
    ((hl i).2 X phys).mono (mul_le_mul_of_nonneg_right (le i).le (sq_nonneg L))⟩⟩

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
