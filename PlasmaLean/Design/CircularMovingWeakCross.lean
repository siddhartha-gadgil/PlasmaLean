/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWorkBound

/-! # Weak gradient tests on all three regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace

variable {U : Set Space} {u : Space → ℝ}

private theorem weak_inner {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]

open CurvedFace

/-- Weak test control for a domain bounded by one or both of the two faces. -/
def WeakCross (i j : CurvedFace) (U : Set Space) : Prop :=
  ∀ {u : Space → ℝ}, ContDiff ℝ 2 u → HasCompactSupport u →
    CrossControl i j (gradient u) (∫ x in U, ‖gradient u x‖^2)

/-- No harmonicity is required for the scalar weak test. -/
theorem weak_cross_gauss (U : Set Space) (cu : ContDiff ℝ 2 u) (ku : HasCompactSupport u)
    {f : Space → ℝ} (cf : ContDiff ℝ 2 f) (kf : HasCompactSupport f)
    (e : Space) (unit : ‖e‖ = 1) :
    (∫ x in U, fieldDiv (fun y => f y • cross (gradient u y) e) x)^2 ≤
      dirichlet f * ∫ x in U, ‖gradient u x‖^2 := by
  obtain ⟨cg,z⟩ := gradient_test cu
  have ma := test_gradient_mem U cu ku
  let W := fun y => cross (gradient u y) e
  have cw : ContDiff ℝ 1 W := (crossBilinear.contDiff.comp cg).clm_apply contDiff_const
  have c := cf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have low (x) : ‖W x‖ ≤ ‖gradient u x‖ := by simpa [unit] using norm_cross_le (gradient u x) e
  have mw : MemLp W 2 (volume.restrict U) :=
    ma.mono cw.continuous.aestronglyMeasurable (Eventually.of_forall low)
  have mf := test_gradient_mem U cf kf
  have eq : (∫ x in U, fieldDiv (fun y => f y • cross (gradient u y) e) x) =
      ⟪mf.toLp _, mw.toLp _⟫ := by
    rw [weak_inner]
    apply integral_congr_ae
    filter_upwards with x
    have d : fieldDiv W x = 0 := by
      apply cross_div_zero (cg.differentiable one_ne_zero x) (differentiableAt_const e)
        (z x)
      simp [fieldCurl,curlOp]
    change fieldDiv (fun y => f y • W y) x = ⟪gradient f x,W x⟫
    rw [fieldDiv_smul (c.differentiable one_ne_zero x) (cw.differentiable one_ne_zero x),
      d,mul_zero,add_zero,QSRank.along,inner_gradient_left]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (mf.toLp _) (mw.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    weak_inner mf mf,weak_inner mw mw] at h
  simp only [real_inner_self_eq_norm_sq] at h
  rw [eq]
  have bd := dirichlet_bound c kf U
  refine h.trans (mul_le_mul bd ?_ (integral_nonneg fun _ => sq_nonneg _)
    ((integral_nonneg fun _ => sq_nonneg _).trans bd))
  apply integral_mono (memLp_two_iff_integrable_sq_norm mw.aestronglyMeasurable |>.mp mw)
    (memLp_two_iff_integrable_sq_norm ma.aestronglyMeasurable |>.mp ma)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (low x) 2

private theorem weak_cross_cont (cu : ContDiff ℝ 2 u) {f : Space → ℝ} (cf : ContDiff ℝ 2 f)
    (e : Space) : ContDiff ℝ 1 (fun y => f y • cross (gradient u y) e) :=
  (cf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smul
    ((crossBilinear.contDiff.comp (gradient_test cu).1).clm_apply contDiff_const)

theorem weak_cross_core (i j : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z))) :
    WeakCross i j (core i.R i.z) := by
  intro u cu ku f cf kf _ e he
  have h := weak_cross_gauss (core i.R i.z) cu ku cf kf e he
  rw [core_gauss i oi axis ci (weak_cross_cont cu cf e),neg_sq] at h
  exact h

theorem weak_cross_exterior (i j : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z))) :
    WeakCross i j (core i.R i.z)ᶜ := by
  intro u cu ku f cf kf _ e he
  have h := weak_cross_gauss (core i.R i.z)ᶜ cu ku cf kf e he
  rw [exterior_gauss i oi axis ci (weak_cross_cont cu cf e) kf.smul_right] at h
  exact h

theorem weak_cross_shell (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    WeakCross i o (core o.R o.z \ core i.R i.z) ∧
    WeakCross o i (core o.R o.z \ core i.R i.z) := by
  constructor <;> intro u cu ku f cf kf van e he <;>
    have h := weak_cross_gauss (core o.R o.z \ core i.R i.z) cu ku cf kf e he <;>
    rw [shell_gauss i o oi oo ci co axis nest (weak_cross_cont cu cf e)] at h
  · simpa only [flux,van,zero_smul,inner_zero_left,mul_zero,integral_zero,sub_zero] using h
  · simpa only [flux,van,zero_smul,inner_zero_left,mul_zero,integral_zero,zero_sub,neg_sq] using h

variable {i j : CurvedFace} {B : Space → Space}

/-- The three fluxes combined by Cauchy–Schwarz. -/
theorem WeakCross.bound (weak : WeakCross i j U)
    (cb : Continuous (B ∘ i.toTestFace.map))
    (tan : ∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0)
    {h : AnglePoint → ℝ} (ch : Continuous h) {Z : Fin 3 → Space → ℝ}
    (cz : ∀ k, ContDiff ℝ 2 (Z k)) (kz : ∀ k, HasCompactSupport (Z k))
    (van : ∀ k q, Z k (j.toTestFace.map q) = 0)
    (tr : ∀ k q, Z k (i.toTestFace.map q) = h q * cross (i.N q) (B (i.toTestFace.map q)) k)
    (cu : ContDiff ℝ 2 u) (ku : HasCompactSupport u) :
    shapeWork i B h (gradient u) ^ 2 ≤
      3 * (∑ k, dirichlet (Z k)) * (∫ x in U, ‖gradient u x‖^2) := by
  rw [cross_work i cb (gradient_test cu).1.continuous ch tan tr]
  let E := ∫ x in U, ‖gradient u x‖^2
  have pe : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hsum : (∑ _k : Fin 3, E) = 3 * E := by simp
  rw [mul_right_comm,mul_comm (3 * _),← hsum]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ => integral_nonneg fun _ => sq_nonneg _) (fun _ _ => pe)
  intro k _
  exact weak cu ku (cz k) (kz k) (van k) (coordVec k) (by simp [coordVec])

/-- A fixed smooth tangential field has bounded Neumann load on every finite trial. -/
theorem WeakCross.work (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (cb : ContDiff ℝ 2 (B ∘ i.toTestFace.map))
    (tan : ∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : AnglePoint → ℝ),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
      shapeWork i B h (gradient u) ^ 2 ≤ C * modeMass S a * (∫ x in U, ‖gradient u x‖^2) := by
  obtain ⟨C,pC,lift⟩ := i.cross_lift j off B cb
  refine ⟨3*C,by positivity,?_⟩
  intro S a h rep u cu ku
  obtain ⟨Z,cz,kz,van,tr,b⟩ := lift S a h rep
  have ch : Continuous h := by
    simpa only [Function.comp_def,rep,Complex.ofReal_re] using
      Complex.continuous_re.comp (facePoly_cont S a)
  apply (weak.bound cb.continuous tan ch cz kz van tr cu ku).trans
  rw [mul_assoc 3 C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num))
    (integral_nonneg fun _ => sq_nonneg _)

end PlasmaLean.Circular.CoilControl.SmoothBoundary
