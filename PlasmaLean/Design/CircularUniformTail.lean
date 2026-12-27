/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCutBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Uniform Dirichlet tail estimates from a derivative bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory AddCircle

local notation "fc" => AddCircle.fourierCoeffOn Real.two_pi_pos

/-- Integration by parts preserves the constant in the uniform bound. -/
theorem coeff_power_uniform (k : ℕ) {g : ℝ → ℂ} {M : ℝ} (cg : ContDiff ℝ k g)
    (pg : Function.Periodic g (2*π)) (b : ∀ t, ‖iteratedDeriv k g t‖ ≤ M)
    (n : ℤ) (hn : n ≠ 0) : ‖fc g n‖ ≤ M / |(n:ℝ)|^k := by
  induction k generalizing g with
  | zero =>
    rw [iteratedDeriv_zero] at b
    rw [pow_zero,div_one]
    refine (coeff_bounded g n).trans ?_
    have h := intervalIntegral.integral_mono_on two_pi_pos.le
      (cg.continuous.norm.intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (c := M)) (fun x _ => b x)
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    apply le_of_eq
    field_simp
  | succ k ih =>
    rw [Nat.cast_succ] at cg
    rw [iteratedDeriv_succ'] at b
    rw [coeff_step (cg.of_le (by simp)) pg hn,pow_succ,← div_div]
    exact div_le_div_of_nonneg_right (ih cg.deriv' (period_deriv pg) b) (abs_nonneg _)

private def w (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2

private theorem sw : Summable w := by
  unfold w
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))

private theorem moment (m : ℕ) {a : ℤ → ℂ} {M : ℝ}
    (h : ∀ n : ℤ, n ≠ 0 → ‖a n‖ ≤ M / |(n:ℝ)|^(m+2))
    (i : ℕ → ℤ) (hi : ∀ j : ℕ, |(i j:ℝ)| = (j:ℝ)+1) :
    Summable (fun j => a (i j)) ∧
      ∀ j : ℕ, ((j:ℝ)+1)^m * ‖a (i j)‖ ≤ M*w j := by
  have bd (j : ℕ) : ((j:ℝ)+1)^m * ‖a (i j)‖ ≤ M*w j := by
    have hn : i j ≠ 0 := by
      intro hz
      have hp : 0 < |(i j:ℝ)| := by rw [hi]; positivity
      simp [hz] at hp
    have hb := h _ hn
    rw [hi,pow_add] at hb
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((j:ℝ)+1)^m)).trans ?_
    apply le_of_eq
    unfold w
    field_simp
  refine ⟨Summable.of_norm ?_,bd⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans (bd j)) (sw.mul_left M)

private theorem expansion (m : ℕ) {g : ℝ → ℂ} {M : ℝ}
    (cg : ContDiff ℝ (↑(m+2 : ℕ)) g) (pg : Function.Periodic g (2*π))
    (b : ∀ t, ‖iteratedDeriv (m+2) g t‖ ≤ M) (N : ℕ) (t : ℝ) :
    |(g t).re - (dirichlet N).scalar (fun x => (g x).re) t| ≤
      (2*∑' j, w j)*M / ((N:ℝ)+1)^m := by
  have h := coeff_power_uniform (m+2) cg pg b
  obtain ⟨p,wp⟩ := moment m h (fun j => j+1)
    (fun j => by simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)])
  obtain ⟨n,wn⟩ := moment m h (fun j => -(j+1))
    (fun j => by simp only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)])
  have sb : Summable (fc g) := Summable.of_add_one_of_neg_add_one p n
  let a := folded (fc g)
  have le (j : ℕ) : ((j:ℝ)+1)^m * ‖a (j+1)‖ ≤ (2*M)*w j := by
    have hn : ‖a (j+1)‖ ≤ ‖fc g (j+1)‖ + ‖fc g (-(j+1))‖ := by
      unfold a folded
      rw [Nat.cast_add,Nat.cast_one]
      exact (norm_add_le _ _).trans_eq (by rw [RCLike.norm_conj])
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
    linarith [wp j,wn j]
  have ha := Summable.of_nonneg_of_le (fun j => by positivity) le (sw.mul_left (2*M))
  have sa : SummableWaves a := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))) ha
  have st := ha.tsum_le_tsum le (sw.mul_left (2*M))
  rw [tsum_mul_left,mul_right_comm] at st
  have eq : (fun x => (g x).re) = fun x => (fc g 0).re + series a x :=
    funext (folded_eval cg.continuous pg sb)
  rw [eq,folded_eval cg.continuous pg sb t]
  exact scalar_error sa ha st N _ t

/-- One constant suffices for every periodic plane-valued input with
a uniform bound on the derivative of order m+2. -/
theorem uniform_tail (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → Plane} {M : ℝ},
    ContDiff ℝ (↑(m+2 : ℕ)) f → Function.Periodic f (2*π) →
    (∀ t, ‖iteratedDeriv (m+2) f t‖ ≤ M) → TailBound m (C*M) f := by
  have hp := sw.tsum_pos (fun i => by unfold w; positivity) 0 (by unfold w; positivity)
  refine ⟨2*∑' j, w j,by positivity,?_⟩
  intro f M cf pf b N t
  have coord (L : Plane →L[ℝ] ℝ) (hl : ∀ x, ‖L x‖ ≤ ‖x‖) :
      |L (f t) - (dirichlet N).scalar (fun u => L (f u)) t| ≤
        (2*∑' j, w j)*M / ((N:ℝ)+1)^m := by
    let A := Complex.ofRealCLM.comp L
    have ca : ContDiff ℝ (↑(m+2 : ℕ)) (A ∘ f) := A.contDiff.comp cf
    have pa : Function.Periodic (A ∘ f) (2*π) := fun x => congrArg A (pf x)
    have ba (x : ℝ) : ‖iteratedDeriv (m+2) (A ∘ f) x‖ ≤ M := by
      rw [iteratedDeriv_eq_iteratedFDeriv,A.iteratedFDeriv_comp_left cf.contDiffAt le_rfl]
      change ‖Complex.ofReal (L (iteratedDeriv (m+2) f x))‖ ≤ M
      rw [Complex.norm_real]
      exact (hl _).trans (b x)
    exact expansion m ca pa ba N t
  rw [Kernel.coords _ f cf.continuous,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  exact ⟨coord (ContinuousLinearMap.fst ℝ ℝ ℝ) norm_fst_le,
    coord (ContinuousLinearMap.snd ℝ ℝ ℝ) norm_snd_le⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
