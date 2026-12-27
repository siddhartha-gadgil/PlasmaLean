/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumCompact

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime)

theorem intensity_ball {χ : Spacetime → ℂ} {T R U V : ℝ} {a : Space}
    (p : 0 ≤ T) (kc : HasCompactSupport χ) (sub : tsupport χ ⊆ slab T)
    (loc : ∀ z ∈ tsupport χ, z.snd ∈ ball a R)
    (D B : Flight.Field)
    (he : ∀ t ∈ Icc 0 T, (∫ x in ball a R, ‖D.val t x‖^2) ≤ U)
    (hb : ∀ t ∈ Icc 0 T, (∫ x in ball a R, ‖B.val t x‖^2) ≤ V) :
    (∫ x in tsupport χ, (intensity D B x)^2) ≤ T * (2*U+2*V) := by
  let C := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph
  let g := fun z : ℝ × Space => (intensity D B (C z))^2
  have mp : MeasurePreserving C volume volume := WithLp.volume_preserving_toLp ℝ Space
  have ct : Continuous g := ((intensity_cont D B).comp C.continuous).pow 2
  have i : IntegrableOn g (Icc 0 T ×ˢ ball a R) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (ct.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall a R))).mono_set (prod_mono_right ball_subset_closedBall)
  rw [← (mp.restrict_preimage kc.measurableSet).integral_comp C.measurableEmbedding
    (fun x => (intensity D B x)^2),Measure.volume_eq_prod]
  refine (setIntegral_mono_set i (Eventually.of_forall fun z => sq_nonneg _)
    (Eventually.of_forall fun z h => ⟨Ioo_subset_Icc_self (sub (show C z ∈ tsupport χ from h)),
      loc (C z) h⟩)).trans ?_
  rw [setIntegral_prod _ i]
  have it := i
  rw [IntegrableOn,← Measure.prod_restrict] at it
  have m (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ x in ball a R, g (t,x)) ≤ 2*U + 2*V := by
    have b (F : Flight.Field) : IntegrableOn (fun x => ‖F.val t x‖^2) (ball a R) :=
      (((F.cont.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall a R)).mono_set ball_subset_closedBall
    have j : IntegrableOn (fun x => g (t,x)) (ball a R) :=
      ((ct.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall a R)).mono_set ball_subset_closedBall
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (he t ht) zero_le_two)
      (mul_le_mul_of_nonneg_left (hb t ht) zero_le_two))
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((b D).const_mul 2) ((b B).const_mul 2)]
    apply integral_mono j ((b D).const_mul 2 |>.add ((b B).const_mul 2))
    intro x
    change (‖D.val t x‖+‖B.val t x‖)^2 ≤ 2*‖D.val t x‖^2 + 2*‖B.val t x‖^2
    nlinarith [sq_nonneg (‖D.val t x‖-‖B.val t x‖)]
  refine (setIntegral_mono_on it.integral_prod_left
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc m).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left p,smul_eq_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
