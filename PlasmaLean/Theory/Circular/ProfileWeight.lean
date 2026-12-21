/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.MirrorGap
public import PlasmaLean.Theory.Circular.Rotation

/-! # Identifying the clipped first variation with the rotating-axis response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set Real MeasureTheory

/-- The two first-variation terms combine into the weight of the rotating
quadrupole. The inverse-root term is integrable at both moving mirrors. -/
theorem weighted {θ : ℝ} (ht : θ ∈ Ioo 0 π) {X : ℝ → ℝ}
    (hx : ContinuousOn X (Icc (-θ) θ)) :
    IntervalIntegrable (fun t => X t / √(2-cos t) * √(cos t - cos θ) +
      ((2-cos t) * (X t / √(2-cos t))) / (2 * √(cos t - cos θ))) volume (-θ) θ ∧
    (∫ t in -θ..θ, X t / √(2-cos t) * √(cos t - cos θ) +
      ((2-cos t) * (X t / √(2-cos t))) / (2 * √(cos t - cos θ))) =
       ∫ t in -θ..θ, Rotation.weight 2 θ t * X t := by
  have hθ := neg_le_self ht.1.le
  have hp (t : ℝ) : 0 < 2-cos t := by linarith [cos_le_one t]
  have hg (t : ℝ) (h : t ∈ Icc (-θ) θ) : 0 ≤ cos t - cos θ := by
    have ha : |t| ≤ θ := abs_le.mpr h
    have c := strictAntiOn_cos.antitoneOn
      (show |t| ∈ Icc 0 π from ⟨abs_nonneg _,ha.trans ht.2.le⟩) (Ioo_subset_Icc_self ht) ha
    simpa [cos_abs] using sub_nonneg.mpr c
  have hq : ContinuousOn (fun t => X t / √(2-cos t)) (uIcc (-θ) θ) := by
    rw [uIcc_of_le hθ]
    exact hx.div (by fun_prop) (fun t _ => (sqrt_pos.mpr (hp t)).ne')
  constructor
  · have hi := (mirror_gap ht).mono_set (Icc_subset_Icc (neg_le_neg ht.2.le) ht.2.le)
    rw [← uIcc_of_le hθ] at hi
    have hf : ContinuousOn (fun t => (2-cos t) * (X t / √(2-cos t)) / 2)
        (uIcc (-θ) θ) := by fun_prop
    apply IntervalIntegrable.add
    · exact (hq.mul (by fun_prop)).intervalIntegrable
    · apply (hi.intervalIntegrable.continuousOn_mul hf).congr_uIoo
      intro t h
      rw [uIoo_of_le hθ] at h
      dsimp
      rw [show 2-cos θ-(2-cos t) = cos t-cos θ by ring,
        abs_of_nonneg (hg t (Ioo_subset_Icc_self h))]
      ring
  · apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le hθ] at h
    simp only [Rotation.weight]
    rw [show 2-cos θ-(2-cos t) = cos t-cos θ by ring]
    obtain hzero | hpos := (hg t h).eq_or_lt
    · simp [← hzero]
    have hs := sqrt_pos.mpr (hp t)
    have hd := sqrt_pos.mpr hpos
    field_simp
    rw [sq_sqrt hpos.le]
    ring

end PlasmaLean.Circular.Clipped
