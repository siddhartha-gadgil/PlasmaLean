/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitCell

/-! # Singular angular generator on moving kinetic patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup RelJump
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open scoped NNReal ENNReal ContDiff

open AngleTest Real
variable {f : Spacetime → Space → ℝ} {K : Set Spacetime}

theorem param_aux (c : ContDiff ℝ 2 (Function.uncurry f)) (i : Fin 3) :
    ContDiff ℝ 1 (fun p : (Spacetime × Space × Space) × ℝ =>
      aux (f p.1.1) i p.1.2.1 p.1.2.2 p.2) := by
  have h := joint_deriv (n := 1) ((orbit_smooth i).of_le (by simp))
  let D := fun z : Spacetime × Space =>
    (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inr ℝ Spacetime Space)
  have hd : ContDiff ℝ 1 D :=
    (c.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_comp contDiff_const
  have e (x : Spacetime) (v : Space) : fderiv ℝ (f x) v = D (x,v) := by
    exact ((c.differentiable (by simp) (x,v)).hasFDerivAt.comp v
      ((hasFDerivAt_const x v (𝕜:=ℝ)).prodMk (hasFDerivAt_id v))).fderiv
  unfold aux
  simp_rw [e]
  exact (hd.comp (contDiff_fst.fst.prodMk (((orbit_smooth i).of_le (by simp)).comp
    (show ContDiff ℝ 1 (fun p : (Spacetime × Space × Space) × ℝ => (p.1.2.1,p.2)) by
      fun_prop)))).clm_apply (h.comp
        (show ContDiff ℝ 1 (fun p : (Spacetime × Space × Space) × ℝ => (p.1.2.2,p.2)) by fun_prop))

theorem cslot (c : ContDiff ℝ 2 (Function.uncurry f)) (y : Spacetime) : ContDiff ℝ 2 (f y) :=
  c.comp (show ContDiff ℝ 2 (fun p : Space => (y,p)) by fun_prop)

theorem param_bound (c : ContDiff ℝ 2 (Function.uncurry f)) (k : IsCompact K) (i : Fin 3) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ x : Space, ‖x‖ ≤ P → ∀ s : ℝ, |s| ≤ 1 →
      |deriv (deriv (curve (f y) i x)) s| ≤ C*‖x‖ := by
  let g (z : Spacetime × Space × Space) := aux (f z.1) i z.2.1 z.2.2
  have l : ContDiff ℝ 1 (Function.uncurry g) := param_aux c i
  have h := (joint_deriv (n := 0) l).continuous
  obtain ⟨C,b⟩ := ((k.prod ((isCompact_closedBall (0:Space) P).prod
    (isCompact_closedBall (0:Space) 1))).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun y hy x hx s hs => ?_⟩
  let u := ‖x‖⁻¹ • x
  have a : ‖u‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [u,h]
    rw [show ‖u‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) h]
  have e : x = ‖x‖ • u := by
    by_cases h : x = 0
    · simp [h]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x).symm
  have z := b ((y,x,u),s) ⟨⟨hy,mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr a⟩,abs_le.mp hs⟩
  rw [AngleTest.factor (cslot c y) i x u ‖x‖ e,abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
    (z.trans (le_max_left _ _))) (norm_nonneg _)

theorem param_op (c : ContDiff ℝ 2 (Function.uncurry f)) (kc : IsCompact K) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ x : Space, ‖x‖ ≤ P → ∀ ν h : ℝ, 0 ≤ ν → 0 < h →
      |operator (f y) x ν h| ≤ C * ν * ‖x‖ := by
  choose C b d using fun i => param_bound c kc i P
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => b _),fun y hy x hx ν h pn ph => ?_⟩
  rw [axes,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨s,t,u,v,e⟩ := pair (AngleTest.smooth (cslot c y) i x) pn ph
  have l : angularStep ν h ≤ 1 := min_le_left _ _
  have k : (angularStep ν h)^2/(6*h) ≤ ν := by
    rw [div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (le_min zero_le_one (sqrt_nonneg _))
      (min_le_right _ _) 2).trans ?_
    rw [sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  rw [e,abs_mul,abs_of_nonneg (show 0 ≤ angularStep ν h ^2/(6*h) by positivity),
    mul_comm (C i),mul_assoc]
  apply mul_le_mul k _ (abs_nonneg _) pn
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith [d i y hy x hx s (u.trans l),d i y hy x hx t (v.trans l)])


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
