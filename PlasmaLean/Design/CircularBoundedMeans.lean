/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCorrections

/-! # Uniform control of the two mean corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation



theorem FourierData.abs_mean {τ m M : ℝ} {f : ℝ → ℝ}
    (fd : FourierData τ f m) (b : ∀ x, |f x| ≤ M) : |m| ≤ M :=
  abs_le.mpr (fd.mean_bound (fun x => (abs_le.mp (b x)).1) (fun x => (abs_le.mp (b x)).2))

theorem bounded_means {τ s r μ B₀ P₀ C₀ D₀ Z₀ M a : ℝ} {P C z : ℝ → ℝ}
    (ht : τ ≠ 0) (hs : s ≠ 0) (hm : 1/4 ≤ μ) (hd : |(1-μ)/s^2| ≤ M)
    (hM : 1 ≤ M) (ha : 0 ≤ a) (hb : |B₀| ≤ a) (hD : |D₀| ≤ a)
    (fp : FourierData τ P P₀) (fc : FourierData τ C C₀)
    (fz : FourierData τ (fun x => C x*z x) Z₀) (hz : Centered s (shift τ s r) μ P₀ P z)
    (hp : ∀ x, |P x-1| ≤ 1/16) (hc : ∀ x, |C x-τ| ≤ |τ|/4)
    (hC : ∀ x, |C x| ≤ M) (bz : ∀ x, |z x| ≤ M) :
    ∃ b t : ℝ, P₀*b+(1-μ)/s^2*t=B₀ ∧ -Z₀*b+C₀*t = -D₀ ∧
      |b| ≤ (16*M^2/|τ|)*a ∧ |t| ≤ (16*M^2/|τ|)*a := by
  have bp : 1-1/16 ≤ P₀ ∧ P₀ ≤ 1+1/16 :=
    fp.mean_bound (fun t => by linarith [(abs_le.mp (hp t)).1])
      (fun t => by linarith [(abs_le.mp (hp t)).2])
  have bc : τ-|τ|/4 ≤ C₀ ∧ C₀ ≤ τ+|τ|/4 :=
    fc.mean_bound (fun t => by linarith [(abs_le.mp (hc t)).1])
      (fun t => by linarith [(abs_le.mp (hc t)).2])
  let d := (1-μ)/s^2
  have dz : |d*Z₀| ≤ |τ|/4 := by
    by_cases e : d = 0
    · rw [e,zero_mul,abs_zero]; positivity
    rw [abs_mul,mul_comm,← le_div_iff₀ (abs_pos.mpr e)]
    apply fz.abs_mean
    intro t
    rw [le_div_iff₀ (abs_pos.mpr e),mul_comm,← abs_mul,mul_left_comm,abs_mul]
    have diff (x) : |P x-P₀| ≤ 1/8 := by
      obtain ⟨lo,hi⟩ := abs_le.mp (hp x)
      rw [abs_le]; constructor <;> linarith
    have b := hz.scaled_bound hs (by linarith) diff t
    have c : |C t| ≤ 2*|τ| := by
      linarith [abs_sub_abs_le_abs_sub (C t) τ,hc t,abs_nonneg τ]
    exact (mul_le_mul c b (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have det := mean_det_bound (P := P₀) (C := C₀) (τ := τ) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) dz
  have pos : 0 < |τ|/4 := by positivity
  obtain ⟨b,t,e,f,u,v⟩ := mean_system (B := B₀) (D := D₀) (abs_pos.mp (pos.trans_le det))
  have aux {x y : ℝ} (hx : |x| ≤ 2*M^2) (hy : |y| ≤ 2*M^2) :
      (|x| * |B₀| + |y| * |D₀|)/|P₀*C₀+d*Z₀| ≤ (16*M^2/|τ|)*a := by
    have h := add_le_add (mul_le_mul hx hb (abs_nonneg _) (by positivity))
      (mul_le_mul hy hD (abs_nonneg _) (by positivity))
    exact ((div_le_div_of_nonneg_right h (abs_nonneg (P₀*C₀+d*Z₀))).trans (div_le_div_of_nonneg_left (by positivity) pos det)).trans_eq (by ring)
  have zm : |Z₀| ≤ M^2 := by
    apply fz.abs_mean
    intro x
    rw [abs_mul,pow_two]
    exact mul_le_mul (hC x) (bz x) (abs_nonneg _) (by linarith)
  refine ⟨b,t,e,f,u.trans (aux ?_ ?_),v.trans (aux ?_ ?_)⟩
  · nlinarith [fc.abs_mean hC]
  · nlinarith
  · nlinarith
  · rw [abs_le]; constructor <;> nlinarith

end PlasmaLean.Circular.Construction.Flow.CircleEquation
