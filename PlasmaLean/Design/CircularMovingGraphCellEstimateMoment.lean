/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellEstimateScale
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Entropy against a local Maxwellian, including initially empty cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f m : X → ℝ}

private theorem cell_shift {x b r : ℝ} (px : 0 ≤ x) (pb : 0 < b) (pr : 0 < r) :
    entropy x (r*b) = entropy x b - Real.log r*x + (r*b-b) := by
  rcases px.eq_or_lt with e|p
  · subst x; simp [entropy]
  unfold entropy
  rw [Real.log_div p.ne' (by positivity), Real.log_div p.ne' pb.ne',
    Real.log_mul pr.ne' pb.ne']
  ring

/-- Reference change within one cell. The same constant term occurs at
both times and cancels, even for an initially empty cell. -/
theorem cell_reference {g : X → ℝ} {r : ℝ} (pr : 0 < r)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) (pm : ∀ x, 0 < m x)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (ef : Integrable (fun x => entropy (f x) (m x)) μ)
    (eg : Integrable (fun x => entropy (g x) (m x)) μ) :
    (∫ x, entropy (f x) (r*m x) - entropy (g x) (r*m x) ∂μ) =
      (∫ x, entropy (f x) (m x) ∂μ) - (∫ x, entropy (g x) (m x) ∂μ) -
      Real.log r * ((∫ x, f x ∂μ) - ∫ x, g x ∂μ) := by
  have a : Integrable (fun x => entropy (f x) (m x)-entropy (g x) (m x)) μ := ef.sub eg
  have b : Integrable (fun x => f x-g x) μ := hf.sub hg
  rw [← integral_sub ef eg,← integral_sub hf hg,← integral_const_mul,
    ← integral_sub a (b.const_mul _)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [cell_shift (pf x) (pm x) pr,cell_shift (pg x) (pm x) pr]
  ring

/-- If the reference density is raised to a positive floor, the initial
cost is at most that floor times the velocity profile. -/
theorem cell_launch {b r p : ℝ} (pb : 0 ≤ b) (pr : 0 < r) (pp : 0 < p) :
    entropy (b*p) (max b r*p) ≤ r*p := by
  rcases le_total b r with h|h
  · rw [max_eq_right h]
    unfold entropy
    rcases pb.eq_or_lt with e|e
    · simp [← e]
    have q : Real.log (b*p/(r*p)) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr
        (mul_le_mul_of_nonneg_right h pp.le))
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b*p by positivity) q,
      show 0 ≤ b*p by positivity]
  rw [max_eq_left h]
  have bp : 0 < b*p := mul_pos (pr.trans_le h) pp
  simp [entropy,div_self bp.ne', (mul_pos pr pp).le]

/-- Fenchel estimate normalized by an arbitrary positive scale, used with
a restricted strip measure and the entropy against the local reference. -/
theorem cell_test {v w : X → ℝ} {c H A : ℝ}
    (pf : ∀ x, 0 ≤ f x) (pm : ∀ x, 0 < m x)
    (hv : Integrable (fun x => v x*f x) μ)
    (he : Integrable (fun x => entropy (f x) (m x)) μ)
    (hb : Integrable (fun x => (Real.exp (w x)-1)*m x) μ)
    (bound : ∀ x, c*v x ≤ w x)
    (budget : (∫ x, entropy (f x) (m x) ∂μ) ≤ H)
    (ref : (∫ x, (Real.exp (w x)-1)*m x ∂μ) ≤ A) :
    c * (∫ x, v x*f x ∂μ) ≤ H + A := by
  apply le_trans _ (add_le_add budget ref)
  rw [← integral_const_mul,← integral_add he hb]
  refine integral_mono (hv.const_mul _) (he.add hb) ?_
  intro x
  dsimp only
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (bound x) (pf x)).trans (dual (pf x) (pm x) _)

/-- Estimate (24). Use the measure restricted to the high-speed part of
the collar. A single hotter Maxwellian moment suffices for the tail. -/
theorem cell_fast {r : X → ℝ} {R c : ℝ}
    (pc : 0 < c) (pr : 0 < R)
    (pf : ∀ x, 0 ≤ f x) (pm : ∀ x, 0 < m x)
    (fast : ∀ᵐ x ∂μ, R ≤ r x)
    (hv : Integrable (fun x => r x*f x) μ)
    (he : Integrable (fun x => entropy (f x) (m x)) μ)
    (hb : Integrable (fun x => Real.exp (2*c*(r x)^2)*m x) μ) :
    c*R*(∫ x, r x*f x ∂μ) ≤ (∫ x, entropy (f x) (m x) ∂μ) +
      Real.exp (-c*R^2) * ∫ x, Real.exp (2*c*(r x)^2)*m x ∂μ := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add he (hb.const_mul _)]
  refine integral_mono_ae (hv.const_mul _) (he.add (hb.const_mul _)) ?_
  filter_upwards [fast] with x h
  have p := pr.trans_le h
  rw [← mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add]
  apply le_trans _ ((dual (pf x) (pm x) (c*(r x)^2)).trans _)
  · apply mul_le_mul_of_nonneg_right _ (pf x)
    rw [mul_assoc,sq]
    gcongr
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (pm x).le
  apply le_trans (sub_le_self _ zero_le_one)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pr.le h 2) pc.le]

private theorem exp_defect (z : ℝ) : Real.exp z - 1 ≤ z*Real.exp z := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

/-- Estimate (25) for the low-speed moment v = r²/ν. The reference
integral uses an R-independent envelope V for that weight, for example
a constant multiple of r²(1+r)³. -/
theorem cell_slow {v V w : X → ℝ} {R c : ℝ}
    (pc : 0 < c) (pr : 0 < R)
    (pf : ∀ x, 0 ≤ f x) (pm : ∀ x, 0 < m x)
    (slow : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ V x ∧ c*v x/R^3 ≤ w x)
    (hv : Integrable (fun x => v x*f x) μ)
    (he : Integrable (fun x => entropy (f x) (m x)) μ)
    (hb : Integrable (fun x => V x * Real.exp (w x)*m x) μ) :
    c*(∫ x, v x*f x ∂μ) ≤ R^3*(∫ x, entropy (f x) (m x) ∂μ) +
      c * ∫ x, V x * Real.exp (w x)*m x ∂μ := by
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (he.const_mul _) (hb.const_mul _)]
  refine integral_mono_ae (hv.const_mul _) ((he.const_mul _).add (hb.const_mul _)) ?_
  filter_upwards [slow] with x hx
  let z := c*v x/R^3
  have pz : 0 ≤ z := div_nonneg (mul_nonneg pc.le hx.1) (by positivity)
  have e : R^3*z = c*v x := mul_div_cancel₀ _ (by positivity)
  have q := mul_le_mul_of_nonneg_left (dual (pf x) (pm x) z) (show 0 ≤ R^3 by positivity)
  rw [← mul_assoc,e,mul_add] at q
  rw [← mul_assoc]
  apply q.trans
  apply add_le_add le_rfl
  rw [← mul_assoc,← mul_assoc c,← mul_assoc c]
  apply mul_le_mul_of_nonneg_right _ (pm x).le
  apply (mul_le_mul_of_nonneg_left (exp_defect z) (show 0 ≤ R^3 by positivity)).trans
  rw [← mul_assoc,e]
  exact mul_le_mul (by gcongr; exact hx.2.1) (Real.exp_le_exp.mpr hx.2.2)
    (Real.exp_pos _).le (mul_nonneg pc.le (hx.1.trans hx.2.1))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
