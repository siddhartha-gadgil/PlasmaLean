/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularSmoothFourier
public import PlasmaLean.Design.CircularReducedStep

/-! # Uniform estimates for the centered periodic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory

private theorem deriv_coe {f : ℝ → ℝ} (h : Differentiable ℝ f) :
    deriv (fun t => (f t : ℂ)) = fun t => Complex.ofReal (deriv f t) :=
  funext fun t => (h t).hasDerivAt.ofReal_comp.deriv

private theorem avg_bound {f : ℝ → ℝ} {ε : ℝ} (hf : ContDiff ℝ 3 f)
    (he : ∀ t, ‖deriv (deriv (deriv f)) t‖ ≤ ε) :
    (‖1/(2*π)‖ * ∫ x in (0:ℝ)..2*π, ‖deriv (deriv (deriv (fun t => (f t : ℂ)))) x‖) ≤ ε := by
  have h₂ : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have h₁ : ContDiff ℝ 1 (deriv (deriv f)) := h₂.deriv'
  rw [deriv_coe (hf.differentiable (by norm_num)),deriv_coe (h₂.differentiable (by norm_num)),
    deriv_coe (h₁.differentiable one_ne_zero)]
  simp only [Complex.norm_real]
  have h := intervalIntegral.integral_mono_on two_pi_pos.le
    (((h₁.continuous_deriv le_rfl).norm).intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := ε)) (fun x _ => he x)
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply le_of_eq
  field_simp

/-- A uniform inverse estimate depending only on the twist, valid for
every admissible scale, selected shift and multiplier. -/
theorem quantitative_solver {τ : ℝ} (ht : τ ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s r μ ε : ℝ} {f : ℝ → ℝ}, GoodFrequency τ s r → s ≠ 0 →
      1/4 ≤ μ → ContDiff ℝ 3 f → Function.Periodic f (2*π) →
      (∀ t, ‖deriv (deriv (deriv f)) t‖ ≤ ε) →
      ∃ (m : ℝ) (v : ℝ → ℝ), FourierData τ f m ∧
        Centered s (shift τ s r) μ m f v ∧ ∀ t, |v t| ≤ K*ε := by
  let d := |τ|/(4*π)
  have hd : 0 < d := by unfold d; positivity
  let w := fun i : ℕ => 1/((i:ℝ)+1)^2
  have hw : Summable w := by
    simpa [w] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))))
  have hp : 0 < ∑' i, w i :=
    hw.tsum_pos (fun i => by unfold w; positivity) 0 (by unfold w; positivity)
  refine ⟨4/d * ∑' i, w i,by positivity,?_⟩
  intro s r μ ε f hf hs hμ h per he
  let g := fun x => (f x : ℂ)
  have hg : ContDiff ℝ 3 g := Complex.ofRealCLM.contDiff.comp h
  have pg : Function.Periodic g (2*π) := fun x => congrArg Complex.ofReal (per x)
  let b := AddCircle.fourierCoeffOn Real.two_pi_pos g
  have bd (n : ℤ) (hn : n ≠ 0) : ‖b n‖ ≤ ε / |(n:ℝ)|^3 :=
    (coeff_decay hg pg n hn).trans (div_le_div_of_nonneg_right (avg_bound h he) (by positivity))
  obtain ⟨hb,hb₁,hb₂,comb⟩ := summable_folded τ bd
  obtain ⟨v,cv,pv,hv⟩ := solve_multiplier hf ht hs hμ (folded b) hb₁ hb₂
  have eq (t : ℝ) : f t = (b 0).re + series (folded b) t := folded_eval hg.continuous pg hb t
  refine ⟨(b 0).re,v,⟨_,hb₁,hb₂,eq⟩,⟨cv,pv,?_⟩,?_⟩
  · intro t
    rw [eq,add_sub_cancel_left]
    exact (hv t).1
  · intro t
    refine (hv t).2.trans ?_
    have summ : Summable fun i : ℕ => 2*cost τ (i+1)*‖folded b (i+1)‖ := by
      simpa only [mul_assoc] using hb₂.mul_left 2
    have est (i : ℕ) : 2*cost τ (i+1)*‖folded b (i+1)‖ ≤ 4/d*ε*w i := by
      refine (mul_le_mul_of_nonneg_left (comb i) (show 0 ≤ 2*cost τ (i+1) by
        unfold cost; positivity)).trans ?_
      apply le_of_eq
      rw [cost,Nat.cast_add_one]
      change 2 * (((i:ℝ)+1)/d) * _ = _
      unfold w
      field_simp
      ring
    refine (summ.tsum_le_tsum est (hw.mul_left _)).trans ?_
    rw [tsum_mul_left,mul_right_comm]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
