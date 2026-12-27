/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInventoryDual

/-! # Interior inventories for several species in one magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


def InteriorWindow (B : Space → Space) (K : Set Space) :=
  ∀ {ι : Type} [Finite ι] (U S : ι → Set Space) (k β h : ι → ℝ) (δ : ℝ),
    (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ K) → (∀ i, IsCompact (S i)) →
    (∀ i, S i ⊆ U i) → (∀ i, 0 < h i) → (∀ i, 0 < β i) → 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∃ F : Space → Space, EqOn F (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) ∧
        ContDiff ℝ 1 (cartField F) ∧ ∀ i, ∃ φ, ReversibleFlow (k i) (cartField F) φ ∧
          ∀ T ∈ Icc 0 (c*L^2), ∃ (n : ℕ) (t : ℝ), t ∈ Ico 0 (h i) ∧ n*h i+t = T ∧
            MomentFloors (β i) δ ((fun x => L • x) '' S i)
              (fun x v => deficit φ ((fun x => L • x) '' U i) (h i) n t (Liouville.phase x v))

theorem interior_window {B : Space → Space} {K W : Set Space}
    (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W) :
    InteriorWindow B K := by
  intro ι inst U S k β h δ op uk cs su ph pb pd
  choose C pc go using fun i => interior_inventory vac cp sub (op i) (uk i)
    (cs i) (su i) (k i) (ph i) (pb i) pd
  have small : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c < C i :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (pc i))
  obtain ⟨c,le,pos⟩ := (small.and self_mem_nhdsWithin).exists
  refine ⟨c,pos,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_all.mpr go] with L pl hl
  obtain ⟨F,eq,cg,all⟩ := reversible_extension vac cp sub pl
  refine ⟨pl,F,eq,cg,?_⟩
  intro i
  obtain ⟨φ,f⟩ := all (k i)
  refine ⟨φ,f,?_⟩
  intro T ht
  let n := ⌊T / h i⌋₊
  have a : n*h i ≤ T := (le_div_iff₀ (ph i)).mp (Nat.floor_le (div_nonneg ht.1 (ph i).le))
  have b : T < (n+1:ℝ)*h i := (div_lt_iff₀ (ph i)).mp (Nat.lt_floor_add_one _)
  have r : T - n*h i ∈ Ico 0 (h i) := ⟨sub_nonneg.mpr a,by linarith⟩
  refine ⟨n,_,r,by ring,(hl i).2 F φ eq f n _ ⟨r.1,r.2.le⟩ ?_⟩
  rw [add_sub_cancel]
  exact ht.2.trans (mul_le_mul_of_nonneg_right (le i).le (sq_nonneg L))

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
