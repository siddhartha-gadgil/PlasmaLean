/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWirePlane
public import PlasmaLean.Design.CircularWireRadial
public import PlasmaLean.Design.CircularWireRealization

/-! # Azimuthal direction of the smooth circular current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {u v y : Space} {r ρ : ℝ} {f : ℝ → ℝ} {K : Set Space}

def azimuth (y u v x : Space) : Space :=
  inner ℝ (x-y) u • v - inner ℝ (x-y) v • u

theorem ring_axis_clear (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (hp : 0 < ρ) (h : ρ < r) {x : Space}
    (xu : inner ℝ (x-y) u = 0) (xv : inner ℝ (x-y) v = 0) :
    x ∉ Metric.cthickening ρ (range (ringPath y u v r)) := by
  have lower : r ≤ Metric.infDist x (range (ringPath y u v r)) := by
    apply (Metric.le_infDist (range_nonempty _)).mpr
    rintro _ ⟨t,rfl⟩
    have d : inner ℝ (x-y) (ringPath y u v r t - y) = 0 := by
      simp [ringPath,inner_smul_right,inner_add_right,xu,xv]
    rw [dist_eq_norm,← sub_sub_sub_cancel_right x _ y]
    have q := norm_sub_sq_real (x-y) (ringPath y u v r t - y)
    rw [d,ring_radius hu hv ho (hp.trans h)] at q
    nlinarith [sq_nonneg ‖x-y‖, norm_nonneg (x-y-(ringPath y u v r t-y))]
  intro hx
  have z := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Metric.mem_cthickening_iff.mp hx)
  rw [ENNReal.toReal_ofReal hp.le] at z
  exact (h.trans_le lower).not_ge z

theorem wire_azimuth (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (ok : LoopOK K (ringPath y u v r))
    (hp : 0 < ρ) (h : ρ < r) (hf : ContDiff ℝ ∞ f)
    (out : ∀ s, ρ^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹) (b : ℝ) (x : Space) :
    ∃ a : ℝ, wireCurrent f b (ringPath y u v r) x = a • azimuth y u v x := by
  obtain ⟨a,c,eq⟩ := wire_plane hf y u v r b x
  have rad := wire_radial hf ok (ring_radius hu hv ho (hp.trans h) y) b x
  rw [eq,inner_add_right,inner_smul_right,inner_smul_right] at rad
  by_cases xu : inner ℝ (x-y) u = 0
  · by_cases xv : inner ℝ (x-y) v = 0
    · have far := ring_axis_clear hu hv ho hp h xu xv
      exact ⟨0, by rw [zero_smul,(wire_exterior hp hf out far 1 b).2]⟩
    refine ⟨-a / inner ℝ (x-y) v,?_⟩
    have z : c = 0 := (mul_eq_zero.mp (by simpa [xu] using rad :
      c * inner ℝ (x-y) v = 0)).resolve_right xv
    simp [eq,azimuth,xu,z,smul_smul,xv]
  refine ⟨c / inner ℝ (x-y) u,?_⟩
  have e : c / inner ℝ (x-y) u * inner ℝ (x-y) v = -a := by
    rw [div_mul_eq_mul_div,div_eq_iff xu]
    linarith
  rw [eq,azimuth,smul_sub,smul_smul,smul_smul,e,neg_smul,sub_neg_eq_add,
    div_mul_cancel₀ _ xu,add_comm]

end PlasmaLean.Circular.CoilControl
