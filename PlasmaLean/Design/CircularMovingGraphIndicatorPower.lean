/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphZeroTwo

/-! # Finite-order zero extension along a defining function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace

variable {U : Set Space} {d : Space → ℝ}

/-- One spatial derivative consumes one power of a defining function.
The coefficient after differentiation is operator valued. -/
theorem indicator_power_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b g : Space → E} (n : ℕ) (cd : ContDiff ℝ n d)
    (cb : ContDiff ℝ n b) (cg : ContDiff ℝ n g)
    (h : ∀ x ∈ frontier U, d x = 0 ∧ ∀ᶠ y in 𝓝 x, b y = d y ^ (n+1) • g y) :
    ContDiff ℝ n (U.indicator b) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    apply cb.continuous.indicator
    intro x hx
    obtain ⟨z,e⟩ := h x hx
    simp [e.self_of_nhds,z]
  | succ n ih =>
    have lo : (n : WithTop ℕ∞) ≤ ↑(n + 1) := by exact_mod_cast Nat.le_succ n
    have hi : (1 : WithTop ℕ∞) ≤ ↑(n + 1) := by exact_mod_cast Nat.succ_pos n
    have p : (n : WithTop ℕ∞) + 1 ≤ ↑(n+1) := by simp
    let M : (Space →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] Space →L[ℝ] E := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space E
    let k (x : Space) := d x • fderiv ℝ g x +
      (↑(n+2) : ℝ) • M (fderiv ℝ d x) (g x)
    have cm : ContDiff ℝ n (fun x => M (fderiv ℝ d x) (g x)) := by
      have r : ContDiff ℝ n M := ContinuousLinearMap.contDiff _
      have u : ContDiff ℝ n (fun x => M (fderiv ℝ d x)) := r.comp (cd.fderiv_right p)
      exact u.clm_apply (cg.of_le lo)
    have ck : ContDiff ℝ n k := by
      unfold k
      exact ((cd.of_le lo).smul (cg.fderiv_right p)).add
        ((contDiff_const (c := (↑(n+2) : ℝ))).smul cm)
    have e (x : Space) (hx : x ∈ frontier U) :
        ∀ᶠ y in 𝓝 x, fderiv ℝ b y = d y ^ (n+1) • k y := by
      have eq : b =ᶠ[𝓝 x] (fun y => d y ^ (n+2) • g y) := (h x hx).2
      filter_upwards [eq.fderiv (𝕜 := ℝ)] with y hy
      rw [hy,fderiv_fun_smul (c := fun x => d x ^ (n+2)) ((cd.differentiable (zero_lt_one.trans_le hi).ne' y).pow (n+2))
        (cg.differentiable (zero_lt_one.trans_le hi).ne' y),fderiv_fun_pow _ (cd.differentiable (zero_lt_one.trans_le hi).ne' y)]
      apply ContinuousLinearMap.ext
      intro v
      have vm : M (fderiv ℝ d y) (g y) v = (fderiv ℝ d y v) • g y := rfl
      simp only [k,add_apply,smul_apply,vm,
        ContinuousLinearMap.smulRight_apply,smul_add,smul_smul,smul_eq_mul,nsmul_eq_mul,
        show n+2-1 = n+1 by omega, pow_succ (d y) (n+1)]
      congr 2
      ring
    obtain ⟨a,r⟩ := indicator_derivative (U := U) (cb.of_le hi) (by
      intro x hx
      obtain ⟨z,t⟩ := h x hx
      rw [t.self_of_nhds,(e x hx).self_of_nhds,z]
      simp)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,r]
    exact ⟨a,by simp,ih (cd.of_le lo) (cb.fderiv_right p) ck
      (fun x hx => ⟨(h x hx).1,e x hx⟩)⟩

/-- Zero extension is Cⁿ if the data vanish to order n+1 near the frontier. -/
theorem indicator_power {b g : Space → ℝ} (n : ℕ) (cd : ContDiff ℝ n d)
    (cb : ContDiff ℝ n b) (cg : ContDiff ℝ n g)
    (h : ∀ x ∈ frontier U, d x = 0 ∧ ∀ᶠ y in 𝓝 x, b y = d y ^ (n+1) * g y) :
    ContDiff ℝ n (U.indicator b) :=
  indicator_power_smul n cd cb cg h

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
