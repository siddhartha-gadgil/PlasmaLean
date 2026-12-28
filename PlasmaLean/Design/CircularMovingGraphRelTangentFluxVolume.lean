/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxAction

/-! # Uniform volume and field budgets in a translated patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


def area (R : ℝ) :=
  4 * volume.real (closedBall (0:Space) (R+‖(!₂[0,1,0]:Space)‖))

theorem area_pos (R : ℝ) : 0 ≤ area R := mul_nonneg (by norm_num) measureReal_nonneg

theorem width_bound (R z : ℝ) (ph : 0 ≤ h) :
    volume.real (patch R z h) ≤ area R * h := by
  let u : Space := !₂[0,1,0]
  have i : IntegrableOn (fun _ : Space => (1:ℝ)) (closedBall 0 (R+‖u‖)) :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have g := in_patch (z:=z) (show u 1 = 1 from rfl) le_rfl ph
    (fun _ => zero_le_one) measurable_const i (fun _ _ => rfl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at g
  refine g.trans ?_
  unfold area
  dsimp only [u]
  nlinarith [mul_nonneg ph
    (measureReal_nonneg (μ:=volume) (s:=closedBall (0:Space) (R+‖(!₂[0,1,0]:Space)‖)))]

theorem double_width (R z : ℝ) (ph : 0 ≤ h) :
    volume.real (patch R z (2*h)) ≤ area R * h := by
  let u : Space := !₂[0,1,0]
  have i : IntegrableOn (fun _ : Space => (1:ℝ)) (closedBall 0 (R+‖u‖)) :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have g := in_patch (z:=z) (show u 1 = 1 from rfl) le_rfl (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ph)
    (fun _ => zero_le_one) measurable_const i (fun _ _ => rfl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at g
  exact g.trans_eq (by unfold area u; ring)

theorem thin_volume (R z : ℝ) (ph : 0 ≤ h) (h₁ : h ≤ 1) :
    volume.real (patch R z (2*h)) ≤ area R * √h :=
  (double_width R z ph).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (by nlinarith)) (area_pos _))

variable {D H : Flight.Field} {c : Space} {M : ℝ}

def energy (D H : Flight.Field) (t : ℝ) (c : Space) (R : ℝ) :=
  (∫ x in ball c (R+2), ‖D.val t x‖^2) + ∫ x in ball c (R+2), ‖H.val t x‖^2

theorem field_cont (D : Flight.Field) (t : ℝ) (c : Space) :
    Continuous (fun x : Space => D.val t (x+c)) :=
  D.cont.comp (continuous_const.prodMk (continuous_id.add continuous_const))

theorem field_squares (D : Flight.Field) (R z h t : ℝ) (c : Space) :
    (∫ x in patch (R+1) z h, ‖D.val t (x+c)‖^2) ≤ ∫ x in ball c (R+2), ‖D.val t x‖^2 := by
  rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) (fun x => ‖D.val t x‖^2)]
  have eq : (fun x => x+c) ⁻¹' ball c (R+2) = ball 0 (R+2) := by
    ext x
    simp [mem_ball,dist_zero_right]
  rw [eq]
  have i := ((field_cont D t c).norm.pow 2).continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_closedBall 0 (R+2))
  exact setIntegral_mono_set (i.mono_set ball_subset_closedBall) (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hx => closedBall_subset_ball (by linarith : R+1 < R+2) hx.1)

theorem size_int (D H : Flight.Field) (R z h t : ℝ) (c : Space) :
    IntegrableOn (fun x => size D H t (x+c)) (patch R z h) :=
  ((field_cont D t c).norm.add (field_cont H t c).norm).continuousOn.integrableOn_compact
    (patch_compact ..)

theorem size_bound (z : ℝ) (ph : 0 < h) (bd : energy D H t c R ≤ M) :
    (∫ x in patch (R+1) z (2*h), size D H t (x+c)) ≤ (area (R+1)+M)*√h := by
  let K := patch (R+1) z (2*h)
  have i (U : Flight.Field) : IntegrableOn (fun x => ‖U.val t (x+c)‖^2) K :=
    ((field_cont U t c).norm.pow 2).continuousOn.integrableOn_compact (patch_compact ..)
  have j : IntegrableOn (fun _ => (1:ℝ)) K := integrableOn_const (patch_compact ..).measure_ne_top
  have l := ((size_int D H (R+1) z (2*h) t c).const_mul (√h))
  have r := j.add (((i D).add (i H)).const_mul h)
  have u := integral_mono l r (fun x => by
    simp only [size,Pi.add_apply]
    nlinarith [sq_nonneg (√h * ‖D.val t (x+c)‖ - 1),sq_nonneg (√h * ‖H.val t (x+c)‖ - 1),
      congrArg (fun y => y * ‖D.val t (x+c)‖^2) (Real.sq_sqrt ph.le),
      congrArg (fun y => y * ‖H.val t (x+c)‖^2) (Real.sq_sqrt ph.le)])
  rw [integral_const_mul,integral_add' j (((i D).add (i H)).const_mul h),setIntegral_const,
    integral_const_mul,integral_add' (i D) (i H),smul_eq_mul,mul_one] at u
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr ph)).mp
  refine u.trans ((add_le_add (double_width _ _ ph.le) (mul_le_mul_of_nonneg_left
    ((add_le_add (field_squares D _ _ _ _ _) (field_squares H _ _ _ _ _)).trans bd) ph.le)).trans_eq ?_)
  rw [mul_left_comm (√h),← pow_two,Real.sq_sqrt ph.le]
  ring

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
