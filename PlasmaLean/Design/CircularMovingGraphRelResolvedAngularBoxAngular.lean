/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxOperator

/-! # Angular collision estimates over a prescribed rate box -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric RelJump
open Average (Spacetime)
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {L C : ℝ} {f : Total}
    {rate : Fin 6 → ℝ → ℝ}

theorem angular_box (pm : ∀ i, 0 < m i) (e : Smooth b) (U L : ℝ) (C S : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, α i ∈ Icc (0:ℝ) U)
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
      (∫ x, |K x|) ≤ 1 → ∀ {f : Total}, Box C f →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) →
      ∀ {δ : ℝ}, 0 < δ → ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray,
      |moment (rayTest K t w (multiplier m b w)) s ((multi h δ).generator 1 δ f)| ≤ M := by
  obtain ⟨A,p,bnd⟩ := normal_operator_box pm e U L
  let D := (ball (0:Space) (L+1)).indicator (fun x => A / ‖x‖^2)
  let F := fun z : Fin 6 × Space => (|C| * |S|) * D z.2
  have i : Integrable F Species.μ :=
    (((AngleTest.majorant (L+1) A).integrable_indicator measurableSet_ball).comp_snd
      Measure.count).const_mul _
  have np : ∀ᵐ z ∂ν, z.2.2 ≠ 0 := by
    have a : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae a)
  refine ⟨|∫ z, F z ∂Species.μ|,abs_nonneg _,?_⟩
  intro α ha rate law h K ck hk nk f box off δ pd t s hs w
  rw [(ray_adjoint pm e h ck hk off δ t s w).2,← Real.norm_eq_abs]
  have ik : Integrable K := ck.continuous.integrable_of_hasCompactSupport hk
  refine (norm_integral_le_of_norm_le
    ((ik.abs.comp_sub_right ((t-s) • (w:Space))).mul_prod i) ?_).trans ?_
  · filter_upwards [box,off,np] with z bz hz nz
    by_cases l : z.2.2 ∈ closedBall (0:Space) L
    · have u : z.2.2 ∈ ball (0:Space) (L+1) :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp l).trans_lt (by linarith))
      simp only [F,D,indicator_of_mem u,norm_mul,Real.norm_eq_abs,abs_of_nonneg bz.1]
      refine (mul_le_mul (bz.2.trans (le_abs_self C))
        (mul_le_mul (mul_le_mul_of_nonneg_right (hs.trans (le_abs_self S)) (abs_nonneg _))
          (bnd ha law _ w _ l nz δ pd) (abs_nonneg _) (by positivity)) (by positivity) (abs_nonneg _)).trans ?_
      exact le_of_eq (by ring)
    have n : 0 ≤ F z.2 := by
      by_cases m : z.2.2 ∈ ball (0:Space) (L+1)
      · simp only [F,D,indicator_of_mem m]
        positivity
      simp [F,D,m]
    rw [hz l,zero_mul,norm_zero]
    exact mul_nonneg (abs_nonneg _) n
  change (∫ z : Phase, |K (z.1 - (t-s) • (w:Space))| * F z.2 ∂volume.prod Species.μ) ≤ _
  rw [integral_prod_mul (fun x => |K (x - (t-s) • (w:Space))|),
    integral_sub_right_eq_self (fun x => |K x|)]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (integral_nonneg (fun _ => abs_nonneg _))).trans
    (mul_le_of_le_one_left (abs_nonneg _) nk)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
