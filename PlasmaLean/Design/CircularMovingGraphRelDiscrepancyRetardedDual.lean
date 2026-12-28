/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedBound

/-! # Spatial probe duality on backwards light cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

abbrev rays (t : ℝ) := sphereLaw.prod (volume.restrict (Ioo (0:ℝ) t))

def along (t : ℝ) (x : Space) (w : Ray × ℝ) : Spacetime :=
  WithLp.toLp 2 (w.2,x+(t-w.2) • (w.1:Space))

def wave (t : ℝ) (Y : Spacetime → ℝ) (x : Space) :=
  ∫ w, Y (along t x w) ∂rays t

variable {t R : ℝ} {D : Set Space} {Y : Spacetime → ℝ} {a : Space} {K : Space → ℝ}

structure Envelope (Y : Spacetime → ℝ) : Prop where
  meas : Measurable Y
  bounded : ∃ C : ℝ, ∀ y, ‖Y y‖ ≤ C

theorem Envelope.ray (h : Envelope Y) (t : ℝ) (x : Space) :
    Integrable (fun w => Y (along t x w)) (rays t) := by
  obtain ⟨C,b⟩ := h.bounded
  exact Integrable.of_bound (h.meas.comp (show Measurable (along t x)
    by unfold along; fun_prop)).aestronglyMeasurable C (ae_of_all _ fun w => b _)

theorem Envelope.wave_int (h : Envelope Y) (t : ℝ) (a : Space) (R : ℝ) :
    IntegrableOn (wave t Y) (ball a R) := by
  obtain ⟨C,b⟩ := h.bounded
  have j := h.meas.comp (show Measurable (fun p : Space × (Ray × ℝ) =>
    along t p.1 p.2) by unfold along; fun_prop)
  have : IsFiniteMeasure (volume.restrict (ball a R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i : Integrable (fun p : Space × (Ray × ℝ) => Y (along t p.1 p.2))
      ((volume.restrict (ball a R)).prod (rays t)) :=
    Integrable.of_bound j.aestronglyMeasurable C (ae_of_all _ fun _ => b _)
  exact i.integral_prod_left

theorem back_slide (h : tsupport K ⊆ ball a R) (sub : closedBall a (R+t) ⊆ D)
    {s : ℝ} (hs : s ∈ Ioo 0 t) (w : Ray) :
    (∫ x in D, Y (WithLp.toLp 2 (s,x)) * K (x-(t-s) • (w:Space))) =
      ∫ x, K x * Y (along t x (w,s)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_add_right_eq_self (fun x => Y (WithLp.toLp 2 (s,x)) *
      K (x-(t-s) • (w:Space))) ((t-s) • (w:Space))]
  · simp only [add_sub_cancel_right,along,mul_comm]
  intro x hx
  apply mul_eq_zero_of_right
  apply image_eq_zero_of_notMem_tsupport
  intro ha
  apply hx
  apply sub
  have d := mem_ball.mp (h ha)
  rw [mem_closedBall,dist_eq_norm]
  rw [dist_eq_norm] at d
  have l := norm_add_le (x-(t-s) • (w:Space)-a) ((t-s) • (w:Space))
  rw [show x-(t-s) • (w:Space)-a+(t-s) • (w:Space) = x-a by abel,
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le),ray_norm,mul_one] at l
  linarith [hs.1]

theorem dual (h : Envelope Y) (ck : Continuous K) (hk : HasCompactSupport K)
    (cp : IsCompact D) (sup : tsupport K ⊆ ball a R) (sub : closedBall a (R+t) ⊆ D) :
    ceiling t D K Y = ∫ x, K x * wave t Y x := by
  have m : MeasurePreserving (WithLp.toLp 2)
      ((volume.restrict (Ioo (0:ℝ) t)).prod (volume.restrict D))
      (volume.restrict (sectionSet t D)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (WithLp.volume_preserving_toLp ℝ Space).restrict_preimage (section_meas t cp.measurableSet)
  obtain ⟨C,b⟩ := h.bounded
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using cp.measure_lt_top (μ:=volume)⟩
  have i (w : Ray) : Integrable (fun p : ℝ × Space => Y (WithLp.toLp 2 p) *
      K (p.2 - (t-p.1) • (w:Space)))
      ((volume.restrict (Ioo (0:ℝ) t)).prod (volume.restrict D)) := by
    obtain ⟨B,bK⟩ := hk.exists_bound_of_continuous ck
    apply Integrable.of_bound ((h.meas.comp m.measurable).mul
      (ck.measurable.comp (show Measurable (fun p : ℝ × Space => p.2 - (t-p.1) • (w:Space))
        by fun_prop))).aestronglyMeasurable (|C| * |B|)
    filter_upwards with p
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul ((b _).trans (le_abs_self _)) ((bK _).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  have d : Integrable (fun p : (Ray × ℝ) × Space => K p.2 * Y (along t p.2 p.1))
      ((rays t).prod volume) := by
    refine ((ck.integrable_of_hasCompactSupport hk).comp_snd (rays t)).mul_bdd
      (h.meas.comp (show Measurable (fun p : (Ray × ℝ) × Space => along t p.2 p.1)
        by unfold along; fun_prop)).aestronglyMeasurable (c:=C) (ae_of_all _ fun _ => b _)
  unfold wave ceiling
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f:=fun x w => K x * Y (along t x w)) d.swap,integral_prod _ d.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with w
  rw [← m.integral_comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph.measurableEmbedding]
  erw [integral_prod _ (i w)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact back_slide sup sub hs w

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
