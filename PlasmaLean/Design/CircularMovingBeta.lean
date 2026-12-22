/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportSecond

/-! # First pressure period correction with a quadratic error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

private theorem avg_estimate {f : ℝ → ℂ} {M : ℝ} (bd : ∀ x, ‖f x‖ ≤ M) :
    ‖(2*(π:ℂ))⁻¹ * ∫ t in (0:ℝ)..2*π, f t‖ ≤ M := by
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pi_pos]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => bd x)) (by positivity)).trans_eq ?_
  rw [sub_zero,abs_of_pos two_pi_pos]
  have : 0 < 2*π := two_pi_pos
  field_simp

theorem mean_error {f g : Angular} {M : ℝ}
    (cf : Continuous (fun p : ℝ × ℝ => f (p.1,p.2)))
    (cg : Continuous (fun p : ℝ × ℝ => g (p.1,p.2)))
    (bd : ∀ x y : ℝ, ‖f (x,y)-g (x,y)‖ ≤ M) :
    ‖mean f - mean g‖ ≤ M := by
  have eq : mean (fun z => f z - g z) = mean f - mean g := by
    have neg : mean (fun z => -g z) = -mean g := by simpa using mean_mul (-1) g
    simp only [sub_eq_add_neg,mean_add (f := f) (g := fun z => -g z) cf cg.neg,neg]
  rw [← eq]
  simpa [mean,coeff2,row,coeff1] using avg_estimate (fun y => avg_estimate fun x => bd x y)

namespace Sources.Valid
variable {p : Scale} {b : Sources} (h : b.Valid p)
include h

theorem va_refined {D A : ℝ} (small : ∀ z ∈ strip p.s, ‖b.E z‖ ≤ A*D^2) :
    StripFunction (p.s-p.σ) (p.slope (A+A)*D^2) (b.va p.ω) := by
  have E : StripFunction p.s (A*D^2) b.E := { h.E with bound := small }
  have nn : 0 ≤ A*D^2 := (norm_nonneg _).trans (small 0 (by simp [strip,p.pos]))
  have first : StripFunction p.s (A*D^2+A*D^2) b.first :=
    E.negative.plus (StripFunction.scalar (mean_bound p.pos E))
  have sol := cohomology p.hp p.hg p.hw (add_nonneg nn nn) first h.first_zero p.hs p.hu p.mid
  rw [show p.slope (A+A)*D^2 = 884736*((A*D^2+A*D^2)/p.γ)/p.σ^6 by unfold Scale.slope; ring]
  exact strip_partial sol.1 (fun z hz => (sol.2.2.2 z hz).2)

theorem first_beta {D A B C K : ℝ} {t q₀ : ℂ}
    (pq : q₀ ≠ 0) (drift : ‖t‖ ≤ K*D)
    (small : ∀ z ∈ strip p.s, ‖b.E z‖ ≤ A*D^2)
    (dt : ‖mean b.T-t‖ ≤ B*D^2) (dq : ‖mean b.Q-q₀‖ ≤ C*D) :
    ‖b.beta p.ω + t/q₀‖ ≤ ((B+p.M*p.slope (A+A)+K*C/‖q₀‖)/p.m)*D^2 := by
  have mid := sub_pos.mpr p.mid
  have prod := (h.Q.restrict (sub_le_self _ p.hs.le)).times (h.va_refined small)
  have raw : ‖mean (b.raw p.ω)-t‖ ≤ (B+p.M*p.slope (A+A))*D^2 := by
    unfold Sources.raw
    rw [mean_add (h.T.trace p.pos) (prod.trace mid),add_sub_right_comm]
    exact ((norm_add_le _ _).trans (add_le_add dt (mean_bound mid prod))).trans_eq (by ring)
  have twist : ‖t*(mean b.Q-q₀)/q₀‖ ≤ (K*C/‖q₀‖)*D^2 := by
    rw [norm_div,norm_mul]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul drift dq (norm_nonneg _) ((norm_nonneg _).trans drift))
      (norm_nonneg _)).trans_eq (by ring)
  have eq : b.beta p.ω + t/q₀ =
      (t*(mean b.Q-q₀)/q₀ - (mean (b.raw p.ω)-t))/mean b.Q := by
    have ne := h.ne
    unfold Sources.beta
    field_simp
    ring
  rw [eq,norm_div]
  have bd := (norm_sub_le _ _).trans (add_le_add twist raw)
  exact ((div_le_div_of_nonneg_right bd (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans bd) p.hm h.twist)).trans_eq (by ring)

theorem first_beta_drift {D A B C K z ν η q₀ : ℝ}
    (pq : 0 < q₀) (drift : |ν+(z-1)*D-η| ≤ K*D)
    (small : ∀ q ∈ strip p.s, ‖b.E q‖ ≤ A*D^2)
    (dt : ∀ x y : ℝ, ‖b.T (x,y)-((ν+(z-1)*D-η:ℝ):ℂ)‖ ≤ B*D^2)
    (dq : ‖mean b.Q-(q₀:ℂ)‖ ≤ C*D) :
    |(b.beta p.ω).re + (ν+(z-1)*D-η)/q₀| ≤ ((B+p.M*p.slope (A+A)+K*C/q₀)/p.m)*D^2 := by
  let t := ν+(z-1)*D-η
  have st := mean_error (f := b.T) (g := fun _ => (t:ℂ)) (h.T.trace p.pos) continuous_const dt
  rw [mean_const] at st
  have r := h.first_beta (by exact_mod_cast pq.ne' : (q₀:ℂ) ≠ 0)
    (show ‖(t:ℂ)‖ ≤ K*D by rw [Complex.norm_real,Real.norm_eq_abs]; exact drift) small st dq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pq,← Complex.ofReal_div] at r
  simpa [t] using (Complex.abs_re_le_norm _).trans r

end Sources.Valid
end PlasmaLean.Circular.CoilControl.Newton
