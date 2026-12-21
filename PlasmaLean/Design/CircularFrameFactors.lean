/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameSolve
public import PlasmaLean.Design.CircularStripBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Frame coefficients on the constant action circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Set

/-- Logarithmic normal factor in the scale of the perturbation. -/
def logFactor (τ s Ω : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) (t : ℝ) :=
  Real.log (multiplier τ s Ω E X W t) / s^2

/-- The derivative in the action direction on the base circle. -/
theorem base_column {r ε : ℝ} {E : Plane → Plane} (sm : SmallError 10 ε 1 5 E)
    (hr : r ∈ Icc 2 4) :
    let U := fun t : ℝ => fderiv ℝ E (t,r) up
    ContDiff ℝ 9 U ∧ Function.Periodic U (2*π) ∧ ∀ t, ‖U t‖ ≤ ε := by
  have h (t : ℝ) := sm.global (t,r)
    (show r ∈ Icc 1 5 by constructor <;> linarith [hr.1,hr.2])
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro t
    have hD : ContDiffAt ℝ 9 (fderiv ℝ E) (t,r) := (h t).1.fderiv_right (by norm_num)
    exact (hD.comp (f := fun x => (x,r)) t (by fun_prop)).clm_apply contDiffAt_const
  · intro t
    let v := ((2*π,0) : Plane)
    have he : (fun x => E (x+v)) = E := by
      funext x
      rw [show x+v = (x.1+2*π,x.2) by ext <;> simp [v]]
      exact sm.1 x
    have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := E) (x := (t,r)) v
    rw [he] at hd
    have ht : (t,r)+v = (t+2*π,r) := by ext <;> simp [v]
    rw [ht] at hd
    exact congrArg (fun A : Plane →L[ℝ] Plane => A up) hd.symm
  · intro t
    have hb := (h t).2 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hb
    have h1 : ‖up‖ = 1 := by simp [up,Prod.norm_def]
    simpa only [h1,mul_one] using (fderiv ℝ E (t,r)).le_of_opNorm_le hb.le up

private theorem scaled_log {s u : ℝ} (hs : |s| ≤ 1) (hu : |u| ≤ 1/4) :
    0 < 1+s^2*u ∧ |Real.log (1+s^2*u) / s^2| ≤ 1/2 := by
  have hsq : s^2 ≤ 1 := by nlinarith [abs_le.mp hs]
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (sq_nonneg s)
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (sq_nonneg s)
  have h : 1/2 ≤ 1+s^2*u := by linarith
  have hp : 0 < 1+s^2*u := by linarith
  refine ⟨hp,?_⟩
  by_cases hz : s = 0
  · simp [hz]
  rw [abs_div,abs_of_nonneg (sq_nonneg s),div_le_iff₀ (sq_pos_of_ne_zero hz),abs_le]
  constructor
  · have hinv : (1+s^2*u)⁻¹ ≤ 1+(1/2)*s^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg s)]
    linarith [Real.one_sub_inv_le_log_of_pos hp]
  · linarith [Real.log_le_sub_one_of_pos hp,sq_nonneg s]

/-- Positivity, uniform logarithm bounds and regularity of the base
multiplier, together with the shear estimate before applying the gauge. -/
theorem base_factors (τ : ℝ) {s r ε : ℝ} {E : Plane → Plane} (sm : SmallError 10 ε 1 5 E)
    (hr : r ∈ Icc 2 4) (hs : |s| ≤ 1) (he : ε ≤ 1/4) :
    let X := fun t : ℝ => (t,r)
    let W := fun _ : ℝ => ((1,0):Plane)
    let Ω := shift τ s r
    (∀ t, 0 < multiplier τ s Ω E X W t) ∧
    (∀ t, |logFactor τ s Ω E X W t| ≤ 1/2) ∧
    ContDiff ℝ 9 (logFactor τ s Ω E X W) ∧ Function.Periodic (logFactor τ s Ω E X W) (2*π) ∧
    ∀ t, |shear τ Ω E X W (fun _ => 1) t - τ| ≤ ε := by
  let U := fun t : ℝ => fderiv ℝ E (t,r) up
  obtain ⟨hc,hp,hb⟩ := base_column sm hr
  have h (t : ℝ) : 0 < 1+s^2*(U t).2 ∧ |Real.log (1+s^2*(U t).2) / s^2| ≤ 1/2 :=
    scaled_log hs ((norm_snd_le (U t)).trans ((hb t).trans he))
  unfold logFactor
  simp only [multiplier,normalFactor,twistColumn,slope,shear,
    Prod.fst_add,Prod.snd_add,zero_mul,zero_add,sub_zero,mul_one,div_one,add_sub_cancel_left]
  refine ⟨fun t => (h t).1,fun t => (h t).2,?_,?_,fun t => (norm_fst_le (U t)).trans (hb t)⟩
  · have cm : ContDiff ℝ 9 (fun t => 1+s^2*(U t).2) :=
      contDiff_const.add (contDiff_const.mul hc.snd)
    exact (cm.log (fun t => (h t).1.ne')).div_const _
  · intro t
    change Real.log (1+s^2*(U (t+2*π)).2) / s^2 = Real.log (1+s^2*(U t).2) / s^2
    rw [show U (t+2*π) = U t from hp t]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
