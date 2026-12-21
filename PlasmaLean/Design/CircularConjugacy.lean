/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLinearSeries
public import PlasmaLean.Design.CircularInvariantCurves
public import PlasmaLean.Design.CircularFieldStability

/-! # Reduction of all-turn magnetic stability to the nonlinear circle equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open CircleEquation

/-- A translated parametrized invariant circle. The action displacement V
may have a nonzero mean. The angular lift H must be invertible. -/
def CircleSolution (τ s r : ℝ) (E : Plane → Plane) : Prop :=
  ∃ (H : ℝ ≃ₜ ℝ) (V : ℝ → ℝ) (c : ℝ), Continuous V ∧
    (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic V (2*π) ∧
    (∀ t, |V t| ≤ 1) ∧ ∀ t,
      let x := (H t,r + V t)
      (H (t + shift τ s r) - (t + shift τ s r)) - (H t - t) =
        s^2 * (τ * V t + (E x).1) ∧
      V (t + shift τ s r) - V t = s^2 * ((E x).2 - c)

/-- The unresolved nonlinear estimate. All parameters in the divisor
bound and both error components are explicit. -/
def CircleProblem (τ : ℝ) : Prop :=
  ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ r, GoodFrequency τ s r →
    ∀ E : Plane → Plane, SmallError n ε 1 5 E → CircleSolution τ s r E

variable {p : Poly} {A B τ : ℝ}

theorem CircleProblem.translated (h : CircleProblem τ) (ht : τ ≠ 0) : TranslatedGraph τ := by
  obtain ⟨n,ε,he,solve⟩ := h
  refine ⟨n,ε,he,?_⟩
  filter_upwards [solve,good_frequency ht] with s hs hr
  obtain ⟨r,hf⟩ := hr
  intro E sm
  obtain ⟨H,V,c,cv,per,pv,b,eq⟩ := hs r hf E sm
  let f := fun x => r + V (H.symm x)
  have fx (t : ℝ) : f (H t) = r + V t := by simp [f]
  refine ⟨f,s^2*c,by unfold f; fun_prop,?_,?_,?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := H.surjective x
    rw [← per,fx,fx,pv t]
  · intro x
    exact ⟨by unfold f; linarith [hf.1.1,(abs_le.mp (b (H.symm x))).1],
      by unfold f; linarith [hf.1.2,(abs_le.mp (b (H.symm x))).2]⟩
  · intro x
    obtain ⟨t,rfl⟩ := H.surjective x
    obtain ⟨a,v⟩ := eq t
    have ang : (twistStep τ s E (H t,f (H t))).1 = H (t+shift τ s r) := by
      rw [fx]
      simp only [twistStep,shift] at a ⊢
      linarith
    rw [ang,fx,fx]
    simp only [twistStep]
    linarith

/-- No unconditional stability claim. This implication isolates the
remaining analytic existence theorem from all magnetic input. -/
theorem MagneticTwist.stable_of_circle {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) (solve : CircleProblem τ) : g.StableAxis :=
  g.stable_of_boundaries hh hp
    (h.invariant_boundaries hh hp hA hB ha hb hd (solve.translated ht))

end PlasmaLean.Circular.Construction.Flow
