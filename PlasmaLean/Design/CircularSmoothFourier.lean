/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularGauge
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Summable Fourier data for smooth periodic forcing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory AddCircle
open scoped ComplexConjugate

local notation "fc" => AddCircle.fourierCoeffOn Real.two_pi_pos

theorem coeff_step {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (pg : Function.Periodic g (2*π)) {n : ℤ} (hn : n ≠ 0) :
    ‖fc g n‖ = ‖fc (deriv g) n‖ / |(n:ℝ)| := by
  have e : g (2*π) = g 0 := by simpa using pg 0
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
    (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _),e,sub_self,mul_zero,zero_sub]
  simp only [norm_mul,norm_div,norm_one,norm_neg,Complex.norm_intCast,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_zero,sub_zero,
    abs_of_pos pi_pos]
  have hp : (π:ℝ) ≠ 0 := pi_pos.ne'
  have h : |(n:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  norm_num
  field_simp

theorem coeff_bounded (g : ℝ → ℂ) :
    ∀ n : ℤ, ‖fc g n‖ ≤ ‖1/(2*π)‖ * ∫ x in (0:ℝ)..2*π, ‖g x‖ := by
  intro n
  rw [AddCircle.fourierCoeffOn_eq_integral,sub_zero,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le).trans ?_
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [norm_smul,AddCircle.fourier_apply,Circle.norm_coe,one_mul]

theorem period_deriv {g : ℝ → ℂ} (pg : Function.Periodic g (2*π)) :
    Function.Periodic (deriv g) (2*π) := by
  intro x
  rw [← deriv_comp_add_const]
  simp_rw [pg _]

theorem coeff_decay {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g)
    (pg : Function.Periodic g (2*π)) :
    ∀ n : ℤ, n ≠ 0 → ‖fc g n‖ ≤
      (‖1/(2*π)‖ * ∫ x in (0:ℝ)..2*π, ‖deriv (deriv (deriv g)) x‖) / |(n:ℝ)|^3 := by
  have h₂ : ContDiff ℝ 2 (deriv g) := hg.deriv'
  have h₁ : ContDiff ℝ 1 (deriv (deriv g)) := h₂.deriv'
  have hM := coeff_bounded (deriv (deriv (deriv g)))
  intro n hn
  rw [coeff_step (hg.of_le (by norm_num)) pg hn,
    coeff_step (h₂.of_le (by norm_num)) (period_deriv pg) hn,
    coeff_step h₁ (period_deriv (period_deriv pg)) hn]
  have : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  refine le_trans ?_ (div_le_div_of_nonneg_right (hM n) (by positivity))
  apply le_of_eq
  field_simp

private theorem summable_decay {b : ℕ → ℂ} {M : ℝ}
    (bound : ∀ i : ℕ, ‖b i‖ ≤ M / ((i:ℝ)+1)^3) :
    Summable (fun i => ‖b i‖) ∧ Summable (fun i : ℕ => ((i:ℝ)+1)*‖b i‖) := by
  have hs : Summable (fun i : ℕ => M*(1/((i:ℝ)+1)^2)) := by
    simpa using (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))).mul_left M)
  have h : Summable (fun i : ℕ => ((i:ℝ)+1)*‖b i‖) := by
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ hs
    intro i
    refine (mul_le_mul_of_nonneg_left (bound i) (by positivity : (0:ℝ) ≤ i+1)).trans ?_
    apply le_of_eq
    field_simp
  exact ⟨Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i =>
    le_mul_of_one_le_left (norm_nonneg _) (by simp)) h,h⟩

def folded (b : ℤ → ℂ) (n : ℕ) := b n + conj (b (-n))

theorem summable_folded (τ : ℝ) {b : ℤ → ℂ} {M : ℝ}
    (bound : ∀ n : ℤ, n ≠ 0 → ‖b n‖ ≤ M / |(n:ℝ)|^3) :
    Summable b ∧ SummableWaves (folded b) ∧
      Summable (fun i : ℕ => cost τ (i+1)*‖folded b (i+1)‖) ∧
      ∀ i : ℕ, ‖folded b (i+1)‖ ≤ (M+M) / ((i:ℝ)+1)^3 := by
  have plus (i : ℕ) : ‖b (i+1)‖ ≤ M / ((i:ℝ)+1)^3 := by
    simpa [abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)] using
      bound (i+1) (by omega)
  have minus (i : ℕ) : ‖b (-(i+1))‖ ≤ M / ((i:ℝ)+1)^3 := by
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)] using
      bound (-(i+1)) (by omega)
  have comb (i : ℕ) : ‖folded b (i+1)‖ ≤ (M+M) / ((i:ℝ)+1)^3 := by
    unfold folded
    rw [Nat.cast_add,Nat.cast_one,add_div]
    refine (norm_add_le _ _).trans ?_
    rw [RCLike.norm_conj]
    exact add_le_add (plus i) (minus i)
  obtain ⟨h,w⟩ := summable_decay (b := fun i => folded b (i+1)) comb
  refine ⟨Summable.of_add_one_of_neg_add_one ?_ ?_,h,?_,comb⟩
  · exact (summable_decay (b := fun i : ℕ => b (i+1)) plus).1.of_norm
  · exact (summable_decay (b := fun i : ℕ => b (-(i+1))) minus).1.of_norm
  · simpa [cost,div_mul_eq_mul_div] using w.div_const (|τ|/(4*π))

private theorem wave_fourier (q : ℕ) (x : ℝ) :
    AddCircle.fourier q (x : AddCircle (2*π)) = wave q x := by
  rw [AddCircle.fourier_coe_apply,wave]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

theorem folded_eval {g : ℝ → ℂ} (cg : Continuous g)
    (pg : Function.Periodic g (2*π)) (hb : Summable (fc g)) (x : ℝ) :
    (g x).re = (fc g 0).re + series (folded (fc g)) x := by
  have : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  let F : C(AddCircle (2*π),ℂ) := ⟨pg.lift,cg.quotient_liftOn' _⟩
  have h : AddCircle.fourierCoeff F = fc g := by
    funext n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,AddCircle.fourierCoeffOn_eq_integral,zero_add,sub_zero]
    rfl
  have sum := AddCircle.hasSum_fourier_series_apply_of_summable (f := F) (h.symm ▸ hb)
    (x : AddCircle (2*π))
  rw [h] at sum
  let T := fun n : ℤ => (fc g n * AddCircle.fourier n (x : AddCircle (2*π))).re
  have hs : HasSum T (g x).re := Complex.hasSum_re sum
  have zero : T 0 = (fc g 0).re := by
    unfold T
    rw [AddCircle.fourier_zero,mul_one]
  have eq (j : ℕ) :
      T j + T (-j) = (folded (fc g) j * wave j x).re := by
    unfold T folded
    rw [AddCircle.fourier_neg,wave_fourier,add_mul,Complex.add_re]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have ht := hs.nat_add_neg
  have he := ht.tsum_eq
  rw [ht.summable.tsum_eq_zero_add, Nat.cast_zero,neg_zero,zero] at he
  have ht' : (∑' j : ℕ, (T (↑(j+1 : ℕ)) + T (-↑(j+1 : ℕ)))) = series (folded (fc g)) x :=
    tsum_congr fun j => eq (j+1)
  rw [ht'] at he
  linarith

/-- Three continuous derivatives suffice for absolute convergence and
the single frequency loss in the multiplier inverse. -/
theorem smooth_fourier (τ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (per : Function.Periodic f (2*π)) : ∃ m : ℝ, FourierData τ f m := by
  let g := fun x => (f x : ℂ)
  have hg : ContDiff ℝ 3 g := Complex.ofRealCLM.contDiff.comp hf
  have pg : Function.Periodic g (2*π) := fun x => congrArg Complex.ofReal (per x)
  obtain ⟨hb,hs,hw,_⟩ := summable_folded τ (coeff_decay hg pg)
  exact ⟨_,_,hs,hw,fun x => folded_eval hg.continuous pg hb x⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
