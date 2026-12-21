/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularComposed
public import PlasmaLean.Design.CircularRescaledRegular

/-! # Uniform high and low derivative estimates for the magnetic circle defect -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem iterated_linear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : ℝ → F} (j : ℕ) (hf : ContDiff ℝ j f) :
    iteratedDeriv j (L ∘ f) = L ∘ iteratedDeriv j f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    have eq : deriv (L ∘ f) = L ∘ deriv f := by
      funext x
      exact (L.hasFDerivAt.comp_hasDerivAt x
        ((hf.differentiable (by simp)) x).hasDerivAt).deriv
    rw [eq]
    rw [Nat.cast_succ] at hf
    exact ih hf.deriv'

private theorem Stage.bound_aux (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hk : (3:ℝ) ≤ k) (ht : |τ| ≤ k) (j : ℕ)
    (cc : ContDiff ℝ j (E ∘ embed r Y)) (t : ℝ)
    (ce : ‖iteratedDeriv j (E ∘ embed r Y) t‖ ≤ (k:ℝ)*(k:ℝ)^j) :
    ‖iteratedDeriv j (rescaledDefect τ s r c E Y) t‖ ≤ (k:ℝ)^(j+3) := by
  let L : Plane →L[ℝ] Plane :=
    (τ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let D := drift s (shift τ s r) Y
  have cd : ContDiff ℝ j D :=
    (((st.smooth j).comp (contDiff_id.add contDiff_const)).sub (st.smooth j)).const_smul _
  have cl := L.contDiff.comp (st.smooth j)
  have cn : ContDiff ℝ j (fun _ : ℝ => c • up) := contDiff_const
  have h1 : (1:ℝ) ≤ k := by linarith
  have bk : 1 ≤ (k:ℝ)^j := one_le_pow₀ h1
  have bc : ‖iteratedDeriv j (fun _ : ℝ => c • up) t‖ ≤ (k:ℝ)^j := by
    rw [iteratedDeriv_const]
    split
    · rw [norm_smul,Real.norm_eq_abs,show ‖up‖ = 1 by simp [up,Prod.norm_def],mul_one]
      linarith [st.offset,show (0:ℝ) ≤ 1/k by positivity]
    · simp
  have bl : ‖L (iteratedDeriv j Y t)‖ ≤ (k:ℝ)*(k:ℝ)^j := by
    change ‖(τ*(iteratedDeriv j Y t).2,(0:ℝ))‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),norm_mul,Real.norm_eq_abs]
    exact mul_le_mul ht ((norm_snd_le _).trans ((st.high j t).trans
      (pow_le_pow_right₀ h1 (Nat.sub_le _ _)))) (norm_nonneg _) (by positivity)
  change ‖iteratedDeriv j (L ∘ Y + E ∘ embed r Y - D - (fun _ => c • up)) t‖ ≤ _
  have c₁ : ContDiff ℝ j (L ∘ Y + E ∘ embed r Y) := cl.add cc
  have c₂ : ContDiff ℝ j (L ∘ Y + E ∘ embed r Y - D) := c₁.sub cd
  rw [iteratedDeriv_sub c₂.contDiffAt cn.contDiffAt,
    iteratedDeriv_sub c₁.contDiffAt cd.contDiffAt,
    iteratedDeriv_add cl.contDiffAt cc.contDiffAt,iterated_linear L j (st.smooth j),
    Function.comp_apply]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add bl ce)) (st.scaled j t))) bc).trans ?_)
  rw [pow_add,pow_add]
  have hp : 2*(k:ℝ)+k^2+1 ≤ (k:ℝ)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-3 by linarith) (sq_nonneg (k:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ (k:ℝ)^j by positivity)]

/-- A single threshold works for all admissible circles and all nonzero
scales. In particular no estimate below uses a lower bound on the scale. -/
theorem residual_bounds (τ : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {s r δ ε c : ℝ} {E : Plane → Plane} {Y : ℝ → Plane},
      Stage τ s r δ E k Y c → δ ≤ 1/2 → r ∈ Icc 2 4 → s ≠ 0 →
      SmallError 300 ε 1 5 E → ε ≤ 1 →
      (∀ j : ℕ, j ≤ 300 → ∀ t, ‖iteratedDeriv j (rescaledDefect τ s r c E Y) t‖ ≤
        (k:ℝ)^(j+3)) ∧
      (∀ j : ℕ, j ≤ 6 → ∀ t, ‖iteratedDeriv j (rescaledDefect τ s r c E Y) t‖ ≤
        1/(k:ℝ)^53) ∧
      Controlled (s^2*(k:ℝ)^276) (defect τ s (shift τ s r) c E (embed r Y)) := by
  obtain ⟨K,hK⟩ := low_residual
  obtain ⟨N,hN⟩ := exists_nat_gt (max 3 |τ|)
  refine ⟨max K (max N (Nat.factorial 300)),?_⟩
  intro k hk s r δ ε c E Y st hd hr hs sm he
  obtain ⟨big,rest⟩ := max_le_iff.mp hk
  obtain ⟨hn,hf⟩ := max_le_iff.mp rest
  obtain ⟨hk3,ht⟩ := max_le_iff.mp (hN.le.trans (Nat.cast_le.mpr hn))
  have high : ∀ j : ℕ, j ≤ 300 → ∀ t, ‖iteratedDeriv j (rescaledDefect τ s r c E Y) t‖ ≤
      (k:ℝ)^(j+3) := by
    intro j hj t
    have cc : ContDiff ℝ j (E ∘ embed r Y) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      exact ((sm.global _ (st.action hd hr x)).1.of_le
        (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ ↑(300:ℕ))).comp x
          (st.embed_smooth j).contDiffAt
    apply st.bound_aux hd hk3 ht j cc t
    refine (st.composed hd hr (by linarith) sm j hj t).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (mul_le_of_le_one_right (by positivity) he).trans
      (Nat.cast_le.mpr ((Nat.factorial_le hj).trans hf))
  obtain ⟨smooth,per⟩ := st.regular hd hr sm
  refine ⟨high,hK k big (smooth.of_le (by norm_num)) per
    (fun j hj => high j (by omega)) (st.rescaled hs),?_⟩
  have eq : defect τ s (shift τ s r) c E (embed r Y) = s^2 • rescaledDefect τ s r c E Y :=
    funext (defect_eq_scaled hs)
  rw [eq]
  have cd : ContDiff ℝ (↑(256+2:ℕ)) (rescaledDefect τ s r c E Y) :=
    smooth.of_le (by norm_num)
  refine ⟨cd.const_smul (s^2),fun t => congrArg (fun x : Plane => s^2 • x) (per t),?_⟩
  intro t
  rw [iteratedDeriv_const_smul cd.contDiffAt,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left ((high _ (by norm_num) t).trans
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ k) (by norm_num))) (sq_nonneg s)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
