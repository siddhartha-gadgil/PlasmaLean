/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationSquare

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


private theorem correlation_iterate {F : ℝ → ℝ}
    (hyp : ∀ x ∈ Icc (0:ℝ) 1, F x ^ 2 ≤ F 1 * F (x^2)) (p : 0 < F 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : ℕ) {b : ℝ}
    (h : F 1 * (t ^ k * b) ≤ |F t|) (hb : 1 < b) (n : ℕ) :
    F 1 * ((t^(2^n))^k * b^(2^n)) ≤ |F (t^(2^n))| := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hn := ht.1
    have hx : t^(2^n) ∈ Icc (0:ℝ) 1 :=
      ⟨pow_nonneg hn _,pow_le_one₀ hn ht.2⟩
    have r := hyp _ hx
    have bp : 0 < b := by linarith
    have u := pow_le_pow_left₀ (by positivity) ih 2
    rw [sq_abs] at u
    rw [pow_succ 2 n,pow_mul,pow_mul b,← pow_mul,mul_comm 2 k,pow_mul]
    apply le_abs.mpr
    left
    apply le_of_mul_le_mul_left _ p
    convert u.trans r using 1
    ring

theorem correlation_bound {f : Space → ℝ} (mf : Measurable f)
    (sf : Integrable (fun x => f x ^ 2) standard) {k : ℕ}
    (near : ∃ M : ℝ, ∀ᶠ x : ℝ in 𝓝[>] 0, |correlation f x| ≤ M*x^k)
    {t : ℝ} (ht : 0 < t) (lt : t ≤ 1) :
    |correlation f t| ≤ correlation f 1 * t^k := by
  have a : 0 ≤ correlation f 1 := by
    rw [correlation_one]
    exact integral_nonneg fun _ => sq_nonneg _
  rcases lt.eq_or_lt with eq|hl
  · rw [eq,abs_of_nonneg a,one_pow,mul_one]
  have hyp : ∀ x ∈ Icc (0:ℝ) 1,
      correlation f x ^ 2 ≤ correlation f 1 * correlation f (x^2) :=
    fun x hx => correlation_sq mf sf (pow_le_one₀ hx.1 hx.2)
  rcases a.eq_or_lt with eq|p
  · have v := hyp t ⟨ht.le,lt⟩
    rw [← eq,zero_mul] at v ⊢
    rw [show correlation f t = 0 by nlinarith,abs_zero]
  by_contra! bad
  let b := |correlation f t| / (correlation f 1 * t^k)
  have bp : 1 < b := (one_lt_div (by positivity)).mpr bad
  have e : correlation f 1 * (t^k * b) ≤ |correlation f t| := by
    unfold b
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨M,hm⟩ := near
  have grow : Tendsto (fun n : ℕ => 2^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have small : Tendsto (fun n : ℕ => t^(2^n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hl).comp grow,
      Eventually.of_forall fun _ => pow_pos ht _⟩
  obtain ⟨n,u,v⟩ := ((small.eventually hm).and
    (((tendsto_pow_atTop_atTop_of_one_lt bp).comp grow).eventually
      (eventually_gt_atTop (M / correlation f 1)))).exists
  have w := (correlation_iterate hyp p ⟨ht.le,lt⟩ k e bp n).trans u
  have big : M < b^(2^n) * correlation f 1 := (div_lt_iff₀ p).mp v
  exact (not_lt_of_ge w) (by
    convert mul_lt_mul_of_pos_right big (show 0 < (t^(2^n))^k by positivity) using 1
    ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
