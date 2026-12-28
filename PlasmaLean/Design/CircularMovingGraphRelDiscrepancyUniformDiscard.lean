/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformBand
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Vanishing discarded mass and approximation by smooth compact functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Real

abbrev slabBall (T R L : ℝ) := (Icc 0 T ×ˢ Icc (-R) R) ×ˢ closedBall (0:Space) L
abbrev Domain := (ℝ × ℝ) × Space
def discard (n : ℕ) (L : ℝ) (x : Domain) := 1 - delay n x.1.1 * band n L x.2

theorem discard_range (n : ℕ) (L : ℝ) (x : Domain) : discard n L x ∈ Icc 0 1 := by
  obtain ⟨l,r⟩ := band_bound n L x.2
  have k : delay n x.1.1 ≤ 1 := smoothTransition.le_one _
  have s : 0 ≤ delay n x.1.1 := smoothTransition.nonneg _
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left l k).trans r),
    sub_le_self _ (mul_nonneg s l)⟩

theorem discard_meas (n : ℕ) (L : ℝ) : Measurable (discard n L) :=
  measurable_const.sub (((delay_smooth n).continuous.measurable.comp
    (measurable_fst.comp measurable_fst)).mul
      ((band_smooth n L).continuous.measurable.comp measurable_snd))

theorem discarded (T R L : ℝ) :
    Tendsto (fun n => ∫ x in slabBall T R L, discard n L x) atTop (𝓝 0) := by
  have k : IsCompact (slabBall T R L) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hn (r : ℝ) : ∀ᵐ p : Space, ‖p‖ ≠ r := by
    simpa [dist_zero_right] using (show ∀ᵐ p : Space, dist p 0 ≠ r from
      ae_iff.mpr (by simpa [sphere] using Measure.addHaar_sphere volume (0:Space) r))
  have hs : ∀ᵐ p : Space, ‖p‖ ≠ L ∧ ‖p‖ ≠ 0 := (hn L).and (hn 0)
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  have v : ∀ᵐ x : Domain, x.1.1 ≠ 0 ∧ ‖x.2‖ ≠ L ∧ ‖x.2‖ ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae ht)).and (Measure.quasiMeasurePreserving_snd.ae hs)
  have e : ∀ᵐ x ∂volume.restrict (slabBall T R L),
      Tendsto (fun n => discard n L x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae v,ae_restrict_mem k.measurableSet] with x hx h
    apply tendsto_const_nhds.congr'
    filter_upwards [delay_one (lt_of_le_of_ne h.1.1.1 hx.1.symm),
      band_one (lt_of_le_of_ne (norm_nonneg _) hx.2.2.symm)
        (lt_of_le_of_ne (mem_closedBall_zero_iff.mp h.2) hx.2.1)] with n a b
    simp [discard,a,b]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ => (1:ℝ)) (fun n => (discard_meas n L).aestronglyMeasurable)
    (integrableOn_const k.measure_lt_top.ne)
    (fun n => ae_of_all _ fun x => (Real.norm_of_nonneg (discard_range n L x).1).trans_le
      (discard_range n L x).2) e

theorem smooth_close {T R L ε : ℝ} {f : Domain → ℝ}
    (i : IntegrableOn f (slabBall T R L)) (p : 0 < ε) :
    ∃ g : Domain → ℝ, HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      (∫ x in slabBall T R L, |f x - g x|) ≤ ε := by
  obtain ⟨g,k,s,e⟩ := (memLp_one_iff_integrable.mpr i).exist_eLpNorm_sub_le
    ENNReal.one_ne_top le_rfl p
  refine ⟨g,k,s.of_le (by simp),?_⟩
  have m := (i.sub (s.continuous.integrable_of_hasCompactSupport k)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm m] at e
  exact (integral_norm_eq_lintegral_eNorm m).trans_le
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans_eq (ENNReal.toReal_ofReal p.le))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
