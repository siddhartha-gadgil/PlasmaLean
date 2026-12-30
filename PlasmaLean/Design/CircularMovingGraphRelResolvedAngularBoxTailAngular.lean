/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailAngular
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxOperator

/-! # The angular tail for a bounded set of rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric RelJump
open Average (Spacetime)
open scoped RealInnerProductSpace ContDiff

namespace Tail
open Rel.Kernel.Local.Reaction

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {A C : ℝ} {f : Total}
    {rate : Fin 6 → ℝ → ℝ}

theorem angular_box (pm : ∀ i, 0 < m i) (e : Smooth b) (U : ℝ)
    (pa : 1 ≤ A) (C S : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L ≥ A,
      ∃ N : ℝ, 0 ≤ N ∧ ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, α i ∈ Icc (0:ℝ) U)
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
      (∫ x, |K x|) ≤ 1 → ∀ {f : Total}, Box C f →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) →
      ∀ {δ : ℝ}, 0 < δ → ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray,
      |moment (rayTest K t w (multiplier m b w)) s ((multi h δ).generator 1 δ f)| ≤
        M + N * probe A f K ((t-s) • (w:Space)) := by
  obtain ⟨B,p,bnd⟩ := normal_operator_box pm e U A
  let D := (ball (0:Space) (A+1)).indicator (fun x => B / ‖x‖^2)
  let F := fun z : Fin 6 × Space => (|C| * |S|) * D z.2
  have i : Integrable F Species.μ :=
    (((AngleTest.majorant (A+1) B).integrable_indicator measurableSet_ball).comp_snd
      Measure.count).const_mul _
  have np : ∀ᵐ z ∂ν, z.2.2 ≠ 0 := by
    have a : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae a)
  refine ⟨|∫ z, F z ∂Species.μ|,abs_nonneg _,?_⟩
  intro L _
  obtain ⟨U₁,pu,bd⟩ := normal_operator_box pm e U L
  refine ⟨|S| * U₁,by positivity,?_⟩
  intro α ha rate law h K ck hk nk f box off δ pd t s hs w
  rw [(ray_adjoint pm e h ck hk off δ t s w).2,← Real.norm_eq_abs]
  have ik : Integrable K := ck.continuous.integrable_of_hasCompactSupport hk
  let a := (t-s) • (w:Space)
  let J := (univ : Set Space) ×ˢ (allSlots A)ᶜ
  let G := fun z : Phase => |K (z.1-a)| * |f z|
  have mj : MeasurableSet J := MeasurableSet.univ.prod
    (MeasurableSet.univ.prod measurableSet_closedBall).compl
  obtain ⟨R,bk⟩ := hk.exists_bound_of_continuous ck.continuous
  have ig : Integrable G ν := by
    refine (((L1.integrable_coeFn f).abs).const_mul R).mono'
      (((ck.continuous.comp (continuous_fst.sub continuous_const)).abs.measurable.mul
        (continuous_abs.measurable.comp (Lp.stronglyMeasurable f).measurable)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_right (bk _) (abs_nonneg _)
  have ij := (ig.indicator mj).const_mul (|S| * U₁)
  have low : Integrable (fun z : Phase => |K (z.1-a)| * F z.2) ν :=
    (ik.abs.comp_sub_right a).mul_prod i
  refine (norm_integral_le_of_norm_le (low.add ij) ?_).trans ?_
  · filter_upwards [box,off,np] with z bz hz nz
    have n : 0 ≤ F z.2 := by
      by_cases m : z.2.2 ∈ ball (0:Space) (A+1)
      · simp only [F,D,indicator_of_mem m]
        positivity
      simp [F,D,m]
    have nn : 0 ≤ |K (z.1-a)| * F z.2 := mul_nonneg (abs_nonneg _) n
    have nt : 0 ≤ |S| * U₁ * J.indicator G z := by
      apply mul_nonneg (by positivity)
      exact indicator_nonneg (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) _
    simp only [Pi.add_apply]
    by_cases l : z.2.2 ∈ closedBall (0:Space) A
    · apply le_add_of_le_of_nonneg _ nt
      have u : z.2.2 ∈ ball (0:Space) (A+1) :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp l).trans_lt (by linarith))
      simp only [F,D,indicator_of_mem u,norm_mul,Real.norm_eq_abs,abs_of_nonneg bz.1]
      refine (mul_le_mul (bz.2.trans (le_abs_self C))
        (mul_le_mul (mul_le_mul_of_nonneg_right (hs.trans (le_abs_self S)) (abs_nonneg _))
          (bnd ha law _ w _ l nz δ pd) (abs_nonneg _) (by positivity)) (by positivity) (abs_nonneg _)).trans ?_
      exact le_of_eq (by ring)
    apply le_add_of_nonneg_of_le nn
    by_cases v : z.2.2 ∈ closedBall (0:Space) L
    · have zj : z ∈ J := ⟨mem_univ _,fun m => l m.2⟩
      have g : 1 ≤ ‖z.2.2‖ := pa.trans (not_le.mp (mt mem_closedBall_zero_iff.mpr l)).le
      have k := (bd ha law z.2.1 w _ v nz δ pd).trans (div_le_self pu (by nlinarith : 1 ≤ ‖z.2.2‖^2))
      rw [indicator_of_mem zj]
      simp only [G,a,norm_mul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (hs.trans (le_abs_self S)) (abs_nonneg _))
        k (abs_nonneg _) (by positivity)) (abs_nonneg _)).trans ?_
      exact le_of_eq (by ring)
    rw [hz v,zero_mul,norm_zero]
    exact nt
  simp only [Pi.add_apply]
  rw [integral_add low ij,integral_const_mul,integral_indicator mj,probe_eq ck.continuous hk]
  apply add_le_add_left
  change (∫ z : Phase, |K (z.1 - (t-s) • (w:Space))| * F z.2 ∂volume.prod Species.μ) ≤ _
  rw [integral_prod_mul (fun x => |K (x - (t-s) • (w:Space))|),
    integral_sub_right_eq_self (fun x => |K x|)]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (integral_nonneg (fun _ => abs_nonneg _))).trans
    (mul_le_of_le_one_left (abs_nonneg _) nk)

end Tail

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
