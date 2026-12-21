/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmallTwist
public import PlasmaLean.Theory.Circular.DegreeOne

/-! # From translated graphs to invariant magnetic curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ s l u : ℝ}

/-- The remaining small-divisor problem. A constant vertical translation
is allowed. There is no intersection assumption on the input perturbation. -/
def TranslatedGraph (τ : ℝ) : Prop :=
  ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ s : ℝ in 𝓝[≠] 0,
    ∀ E : Plane → Plane, SmallError n ε 1 5 E →
      let T := twistStep τ s E
      ∃ (f : ℝ → ℝ) (c : ℝ), Continuous f ∧ Function.Periodic f (2*π) ∧
        (∀ α, f α ∈ Icc 1 5) ∧ ∀ α, (T (α,f α)).2 = f (T (α,f α)).1 + c

private theorem onto_angle {n : ℕ} {ε : ℝ} {E : Plane → Plane} (sm : SmallError n ε l u E)
    {f : ℝ → ℝ} (cf : Continuous f) (per : Function.Periodic f (2*π))
    (bounds : ∀ α, f α ∈ Icc l u) :
    Function.Surjective (fun α => (twistStep τ s E (α,f α)).1) := by
  let H := fun α => E (α,f α)
  have ph : Function.Periodic H (2*π) := by
    intro α
    unfold H
    rw [per α]
    exact sm.1 (α,f α)
  have ch : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro α
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) α 0
    rw [zero_add] at hm
    let β := α - m • (2*π)
    have c := (sm.2 (β,f β) ⟨Ico_subset_Icc_self hm,bounds β⟩).1.continuousAt
    have cb : ContinuousAt H β :=
      c.comp (f := fun t => (t,f t)) (by fun_prop)
    have eq : H = fun t => H (t - m • (2*π)) := funext fun t => ((ph.zsmul m).sub_eq t).symm
    rw [eq]
    exact cb.comp (f := fun t => t - m • (2*π)) (by fun_prop)
  apply degree_one (T := 2*π) (by positivity)
  · change Continuous (fun α => α + omega*(2*π) + s^2 * (τ*f α + (H α).1))
    fun_prop
  · intro α
    change α+2*π + omega*(2*π) + s^2 * (τ*f (α+2*π) + (H (α+2*π)).1) =
      α + omega*(2*π) + s^2 * (τ*f α + (H α).1) + 2*π
    rw [per α,ph α]
    ring

theorem Represents.invariant {g : Flow p (2*π)} {e : OpenPartialHomeomorph Plane Plane}
    {n : ℕ} {ε : ℝ} {E : Plane → Plane}
    (rep : g.Represents e A B s l u (twistStep τ s E))
    (sm : SmallError n ε l u E) (hit : MeetsGraphs l u (twistStep τ s E))
    {f : ℝ → ℝ} {c : ℝ} (cf : Continuous f) (per : Function.Periodic f (2*π))
    (bounds : ∀ α, f α ∈ Icc l u)
    (eq : ∀ α, (twistStep τ s E (α,f α)).2 = f (twistStep τ s E (α,f α)).1 + c) :
    let C := Set.range (fun α => e.symm (s • polarPoint A B (α,f α)))
    g.returnMap '' C = C := by
  have zero := hit.no_translation cf per bounds eq
  subst c
  let a := fun α => (twistStep τ s E (α,f α)).1
  let X := fun α => e.symm (s • polarPoint A B (α,f α))
  have act (α : ℝ) : g.returnMap (X α) = X (a α) := by
    obtain ⟨_,src,_,ret⟩ := rep (α,f α) (bounds α)
    have t : twistStep τ s E (α,f α) = (a α,f (a α)) :=
      Prod.ext rfl (by simpa only [add_zero] using eq α)
    rw [t] at ret
    exact (e.left_inv src).symm.trans (congrArg e.symm ret)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨α,rfl⟩,rfl⟩
    exact ⟨a α,(act α).symm⟩
  · rintro _ ⟨β,rfl⟩
    obtain ⟨α,hα⟩ := onto_angle (τ := τ) (s := s) sm cf per bounds β
    exact ⟨X α,⟨α,rfl⟩,(act α).trans (congrArg X hα)⟩

end PlasmaLean.Circular.Construction.Flow
