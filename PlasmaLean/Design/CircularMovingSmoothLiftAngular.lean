/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftMotion
public import PlasmaLean.Design.CircularMovingOrbitDifferenceBound

/-! # Angular translations of smooth vector weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


namespace Frequency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weight_deriv (n : ℕ) {F G : ℝ → E} (d : ∀ t, HasDerivAt F (G t) t)
    (t h : ℝ) : HasDerivAt (Δ_[h] ^[n] F) (Δ_[h] ^[n] G t) t := by
  induction n generalizing t with
  | zero => exact d t
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have e : HasDerivAt (fun y => Δ_[h] ^[n] F (y+h))
        (Δ_[h] ^[n] G (t+h)) t := by
      simpa [Function.comp_def] using (ih (t+h)).scomp t ((hasDerivAt_id' t).add_const h)
    exact e.sub (ih t)

private theorem smooth_difference {m : Plane → E} (cm : ContDiff ℝ ∞ m)
    (e : Plane) (a : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ angularCell, ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+a*h ≤ r →
      ‖Δ_[h] ^[a] (fun z => m (q+z • e)) t‖ ≤ C * h^a := by
  induction a generalizing m with
  | zero =>
    have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
    have c : Continuous (fun p : Plane × ℝ => m (p.1+p.2 • e)) :=
      cm.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
    obtain ⟨A,hA⟩ := (cp.prod (isCompact_Icc (a := 0) (b := r))).exists_bound_of_continuousOn
      c.continuousOn
    refine ⟨|A|,abs_nonneg _,?_⟩
    intro q hq t h ht _ lt
    simp only [Nat.cast_zero,zero_mul,add_zero] at lt
    rw [pow_zero,mul_one]
    exact (hA (q,t) ⟨hq,ht,lt⟩).trans (le_abs_self _)
  | succ a ih =>
    let g : Plane → E := fun q => fderiv ℝ m q e
    have cg : ContDiff ℝ ∞ g := (cm.fderiv_right (by simp)).clm_apply contDiff_const
    obtain ⟨C,pC,b⟩ := ih cg
    refine ⟨C,pC,?_⟩
    intro q hq t h ht hh lt
    simp only [Nat.cast_add,Nat.cast_one] at lt
    let F := fun z : ℝ => m (q+z • e)
    let G := fun z : ℝ => g (q+z • e)
    have df (z) : HasDerivAt F (G z) z := by
      have dz : HasDerivAt (fun u : ℝ => q + u • e) e z := by
        simpa using ((hasDerivAt_id' z).smul_const e).const_add q
      exact ((cm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z dz)
    have bd (y : ℝ) (hy : y ∈ Icc t (t+h)) : ‖Δ_[h] ^[a] G y‖ ≤ C * h^a :=
      b q hq y h (ht.trans hy.1) hh (by linarith [hy.2])
    have le := le_add_of_nonneg_right (a := t) hh
    have res := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (weight_deriv a df y h).hasDerivWithinAt) bd
      (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
    rw [add_sub_cancel_left,Real.norm_of_nonneg hh,mul_assoc,← pow_succ] at res
    rw [Function.iterate_succ_apply']
    exact res

/-- Multipliers used by the finite-difference product rule. -/
def angularWeight (m : Plane → E) (e : Plane) (h : ℝ) (a : ℕ) (t : ℝ) (q : Plane) :=
  Δ_[h] ^[a] (fun z => m (q+z • e)) t

omit [NormedSpace ℝ E] in
theorem angularWeight_succ (m : Plane → E) (e : Plane) (h : ℝ) (a : ℕ) (t : ℝ) :
    angularWeight m e h (a+1) t =
      angularWeight m e h a (t+h) - angularWeight m e h a t := by
  funext q
  simp only [angularWeight,Function.iterate_succ_apply',fwdDiff,Pi.sub_apply]

theorem angularWeight_smooth {m : Plane → E} (cm : ContDiff ℝ ∞ m)
    (e : Plane) (h : ℝ) (a : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (angularWeight m e h a t) := by
  induction a generalizing t with
  | zero => exact cm.comp (contDiff_id.add contDiff_const)
  | succ a ih =>
    rw [angularWeight_succ]
    exact (ih (t+h)).sub (ih t)

theorem angularWeight_fderiv {m : Plane → E} (cm : ContDiff ℝ ∞ m)
    (e : Plane) (h : ℝ) (a : ℕ) (t : ℝ) (q : Plane) :
    fderiv ℝ (angularWeight m e h a t) q = angularWeight (fderiv ℝ m) e h a t q := by
  induction a generalizing t with
  | zero =>
    have d := (cm.differentiable (by simp) (q+t • e)).hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).add_const (t • e))
    exact d.fderiv
  | succ a ih =>
    have c (z) := (angularWeight_smooth cm e h a z).differentiable (by simp) q
    rw [angularWeight_succ,angularWeight_succ,fderiv_sub (c _) (c _),ih,ih,Pi.sub_apply]

theorem angularWeight_bound {m : Plane → E} (cm : ContDiff ℝ ∞ m)
    (e : Plane) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ q ∈ angularCell,
      ‖angularWeight m e (dyStep j) a (b • dyStep j) q‖ ≤ C * dyStep j ^ a ∧
      ‖fderiv ℝ (angularWeight m e (dyStep j) a (b • dyStep j)) q‖ ≤ C * dyStep j ^ a := by
  obtain ⟨A,pA,hA⟩ := smooth_difference cm e a (b+a:ℝ)
  obtain ⟨B,pB,hB⟩ := smooth_difference (cm.fderiv_right (by simp)) e a (b+a:ℝ)
  refine ⟨max A B,pA.trans (le_max_left _ _),?_⟩
  intro j q hq
  have p := dyStep_pos j
  have t : b • dyStep j + a * dyStep j ≤ (b+a:ℝ) := by
    rw [nsmul_eq_mul,← add_mul]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  have z : 0 ≤ b • dyStep j := nsmul_nonneg p.le _
  rw [angularWeight_fderiv cm]
  exact ⟨(hA q hq _ _ z p.le t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hB q hq _ _ z p.le t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
