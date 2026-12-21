/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCircleTheorem

/-! # A nested sequence of invariant section boundaries -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} (g : Flow p (2*π))

def NestedSections : Prop :=
  ∃ K : ℕ → Set Plane, (∀ n, SectionRegion (K n) ∧
    g.returnMap '' frontier (K n) = frontier (K n) ∧ K (n+1) ⊆ interior (K n)) ∧
    ∀ U ∈ 𝓝 (0:Plane), ∀ᶠ n in atTop, K n ⊆ U

theorem nested_of_boundaries
    (inv : ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧
      g.returnMap '' frontier K = frontier K) : g.NestedSections := by
  let ball := fun n : ℕ => Metric.ball (0:Plane) (1/((n:ℝ)+1))
  have around (n : ℕ) : ball n ∈ 𝓝 (0:Plane) := Metric.ball_mem_nhds _ (by positivity)
  let State := fun n => { K : Set Plane // SectionRegion K ∧
    g.returnMap '' frontier K = frontier K ∧ K ⊆ ball n }
  obtain ⟨K,sub,hK,eq⟩ := inv _ (around 0)
  have step (n : ℕ) (S : State n) : ∃ T : State (n+1), T.val ⊆ interior S.val := by
    obtain ⟨L,hL,region,stable⟩ := inv _
      (inter_mem (interior_mem_nhds.mpr S.property.1.around) (around (n+1)))
    exact ⟨⟨L,region,stable,hL.trans inter_subset_right⟩,hL.trans inter_subset_left⟩
  choose nextState inside using step
  let seq : (n : ℕ) → State n := Nat.rec (motive := State) ⟨K,hK,eq,sub⟩ nextState
  refine ⟨fun n => (seq n).val,fun n =>
    ⟨(seq n).property.1,(seq n).property.2.1,inside n (seq n)⟩,?_⟩
  intro U hU
  obtain ⟨ε,he,hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (seq n).property.2.2.trans ((Metric.ball_subset_ball ?_).trans hu)
  have h : 1/ε ≤ (n:ℝ)+1 := by
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ he] at h
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)

end PlasmaLean.Circular.Construction.Flow
