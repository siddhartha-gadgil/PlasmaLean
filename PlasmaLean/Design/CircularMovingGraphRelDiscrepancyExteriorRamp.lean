/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCone
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeWeight
public import TauCeti.Analysis.ODE.Gronwall.Integrable

/-! # Squared phase distance on damped cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open Column Real

theorem ramp (c : Space) (R T : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ ψ : ℝ × Space → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ (∀ t ∈ Icc 0 T, ∀ x, ψ (t,x) ≤ 1) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ ball c (R-ε-t), ψ (t,x) = 1) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∉ ball c (R-t), ψ (t,x) = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -(0:ℝ) * ψ (t,x)) := by
  let A := smoothTransition ε * smoothTransition (ε^2)
  have a : 0 < A := mul_pos (smoothTransition.pos_of_pos p)
    (smoothTransition.pos_of_pos (by positivity))
  let g := fun x : ℝ => smoothTransition (x / A)
  have cg : ContDiff ℝ 1 g := smoothTransition.contDiff.comp (contDiff_id.div_const A)
  have mg : Monotone g := fun _ _ h => smoothTransition.monotone
    (div_le_div_of_nonneg_right h a.le)
  have z : g 0 = 0 := smoothTransition.zero_of_nonpos (by simp)
  let v := reflectTime (coneHalf c R 0)
  have cv : ContDiff ℝ 1 v := reflect_smooth (coneHalf_smooth _ _ _)
  refine ⟨g ∘ v,cg.comp cv,(reflected_compact c R 0).comp_left z,
    fun _ => smoothTransition.nonneg _,fun _ _ _ => smoothTransition.le_one _,?_,?_,?_⟩
  · intro t ht x h
    have d : ‖x-c‖ < R-ε-t := mem_ball_iff_norm.mp h
    apply smoothTransition.one_of_one_le
    apply (one_le_div a).mpr
    simp only [v,reflectTime,ite_eq_left ht.1,coneHalf,neg_zero,zero_mul,exp_zero,one_mul,coneBase]
    exact mul_le_mul (smoothTransition.monotone (by linarith [norm_nonneg (x-c)] : ε ≤ R-t))
      (smoothTransition.monotone (by nlinarith [norm_nonneg (x-c)] :
        ε^2 ≤ (R-t)^2-‖x-c‖^2)) (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  · intro t ht x h
    have d := not_lt.mp (mt mem_ball_iff_norm.mpr h)
    simp only [Function.comp_apply,v,reflectTime,ite_eq_left ht.1,coneHalf_zero c 0 x
      (show R ≤ ‖x-c‖ + t by linarith),z]
  intro t ht x u hu
  have e : v =ᶠ[𝓝 (t,x)] coneHalf c R 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds ht.1)] with z hz
    exact ite_eq_left (le_of_lt hz)
  have b := coneHalf_transport c R 0 t x u hu
  simp only [neg_zero,zero_mul] at b ⊢
  rw [fderiv_comp (t,x) (cg.differentiable one_ne_zero _) (cv.differentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply,e.fderiv_eq]
  rw [← mul_one (fderiv ℝ (coneHalf _ _ _) _ _),← smul_eq_mul,map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg b (show 0 ≤ deriv g (v (t,x)) from mg.deriv_nonneg)

theorem scalar {T K C F B : ℝ} {X E : ℝ → ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hf : 0 ≤ F) (hb : 0 ≤ B)
    (cx : ContinuousOn X (Icc 0 T)) (ce : Continuous E) (px : ∀ t, 0 ≤ X t)
    (bal : ∀ t ∈ Icc 0 T, X t + (-(0:ℝ)-(1+K)) * (∫ s in (0:ℝ)..t, X s) ≤
      X 0 + C * ∫ s in (0:ℝ)..t, E s)
    (cost : ∀ t ∈ Icc 0 T, E t ≤ (∫ s in (0:ℝ)..t, X s * F + B) * t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t ≤ (X 0 + C*T^3*B) * exp ((1+K+C*T^2*F)*T) := by
  have pt := ht.1.trans ht.2
  have k : 0 ≤ 1+K+C*T^2*F := by positivity
  have b (u) (hu : u ∈ Icc 0 T) :
      X u ≤ X 0 + C*T^3*B + (1+K+C*T^2*F) * ∫ s in (0:ℝ)..u, X s := by
    let W := (∫ s in (0:ℝ)..u, X s) * F + T*B
    have p : 0 ≤ ∫ s in (0:ℝ)..u, X s :=
      intervalIntegral.integral_nonneg hu.1 fun _ _ => px _
    have j : 0 ≤ W := by unfold W; positivity
    have i : (∫ s in (0:ℝ)..u, E s) ≤ T*(W*T) := by
      refine (intervalIntegral.integral_mono_on hu.1 (ce.intervalIntegrable ..)
        (intervalIntegrable_const (c:=W*T)) ?_).trans ?_
      · intro s hs
        have n := Icc_subset_Icc_right hu.2 hs
        have cs := (cx.mono (Icc_subset_Icc_right n.2)).intervalIntegrable_of_Icc
          (μ:=volume) hs.1
        apply (cost s n).trans
        apply mul_le_mul _ n.2 hs.1 j
        rw [intervalIntegral.integral_add (cs.mul_const F) intervalIntegrable_const,
          intervalIntegral.integral_mul_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval
          le_rfl hs.1 hs.2 (ae_of_all _ px)
          ((cx.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)) hf)
          (mul_le_mul_of_nonneg_right n.2 hb)
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
    unfold W at i
    linarith only [bal u hu,mul_le_mul_of_nonneg_left i hc]
  have z := TauCeti.le_mul_exp_of_le_add_mul_integral cx.integrableOn_Icc k
    ((ae_restrict_mem measurableSet_Icc).mono b) ht (b t ht)
  rw [sub_zero] at z
  exact z.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 k)) (add_nonneg (px 0) (by positivity)))
