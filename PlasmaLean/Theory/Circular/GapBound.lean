/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Well
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform inverse-slope bounds around the two continued turning points -/

@[expose] public section
namespace PlasmaLean.Circular
open Real Set Filter Topology

private theorem ordered {f : ℝ → ℝ} {x y s r : ℝ}
    (h : ∀ t ∈ Icc (-π) π, ∃ d, HasDerivAt f d t ∧ |d - sin t| < r)
    (hs : 4*r ≤ |sin s|) (hx : x ∈ Icc (-π) π) (hy : y ∈ Icc (-π) π)
    (hxs : |x-s| ≤ r) (hys : |y-s| ≤ r) (hxy : x < y) :
    (2*r)*|y-x| ≤ |f y - f x| := by
  have sub : Icc x y ⊆ Icc (-π) π := Icc_subset_Icc hx.1 hy.2
  have diff (t : ℝ) (ht : t ∈ Icc x y) : DifferentiableAt ℝ f t := by
    obtain ⟨d,hd,_⟩ := h t (sub ht)
    exact hd.differentiableAt
  obtain ⟨m,hm,he⟩ := exists_deriv_eq_slope f hxy
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (diff t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have hms : |s-m| ≤ r := by
    rw [abs_sub_comm]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hxs).1,hm.1],
      by linarith [(abs_le.mp hys).2,hm.2]⟩
  obtain ⟨d,hd,herr⟩ := h m (sub (Ioo_subset_Icc_self hm))
  have h₁ := (abs_sub_abs_le_abs_sub (sin s) (sin m)).trans
    ((abs_sin_sub_sin_le s m).trans hms)
  have h₂ := abs_sub_abs_le_abs_sub (sin m) d
  rw [abs_sub_comm (sin m)] at h₂
  rw [hd.deriv] at he
  rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he, abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem comparison {f : ℝ → ℝ} {x y s r : ℝ}
    (h : ∀ t ∈ Icc (-π) π, ∃ d, HasDerivAt f d t ∧ |d - sin t| < r)
    (hs : 4*r ≤ |sin s|) (hx : x ∈ Icc (-π) π) (hy : y ∈ Icc (-π) π)
    (hxs : |x-s| ≤ r) (hys : |y-s| ≤ r) :
    (2*r)*|y-x| ≤ |f x - f y| := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [abs_sub_comm (f x)]
    exact ordered h hs hx hy hxs hys hxy
  · simp [hxy]
  · rw [abs_sub_comm y]
    exact ordered h hs hy hx hys hxs hxy

private theorem close_root {θ δ : ℝ} (ht : θ ∈ Ioo 0 π) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Icc 0 π, |cos x - cos θ| < η → |x-θ| < δ := by
  let h := min (δ/2) (min (θ/2) ((π-θ)/2))
  have hpos : 0 < h := by
    unfold h
    have hθ := ht.1
    have hπ := sub_pos.mpr ht.2
    positivity
  have hd' : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hlo : θ-h ∈ Icc 0 π := by
    have hl : h ≤ θ/2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith,by linarith [ht.2]⟩
  have hhi : θ+h ∈ Icc 0 π := by
    have hl : h ≤ (π-θ)/2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1],by linarith⟩
  have h₁ := strictAntiOn_cos hlo (Ioo_subset_Icc_self ht) (by linarith)
  have h₂ := strictAntiOn_cos (Ioo_subset_Icc_self ht) hhi (by linarith)
  refine ⟨min (cos (θ-h) - cos θ) (cos θ - cos (θ+h)),
    lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂), ?_⟩
  intro x hx he
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp he
  apply abs_lt.mpr
  constructor
  · by_contra! hbad
    have hle := strictAntiOn_cos.antitoneOn hx hlo (by linarith)
    linarith [(abs_lt.mp e₁).2]
  · by_contra! hbad
    have hle := strictAntiOn_cos.antitoneOn hhi hx (by linarith)
    linarith [(abs_lt.mp e₂).1]


/-- The two simple mirrors are close to the original ones, with uniform
lower bounds for the gap in fixed collars, independent of the chosen
accuracy for the mirror locations. -/
theorem simple_gap_bound {S : ℝ → ℝ → ℝ} {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |S e t - (2-cos t)| < δ ∧ ∃ d, HasDerivAt (S e) d t ∧ |d - sin t| < δ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ),
      ∃ a b : ℝ, -π < a ∧ a < 0 ∧ 0 < b ∧ b < π ∧
        S e a = 2-cos θ ∧ S e b = 2-cos θ ∧ deriv (S e) a < 0 ∧ 0 < deriv (S e) b ∧
        (∀ t ∈ Icc (-π) π, S e t < 2-cos θ ↔ t ∈ Ioo a b) ∧
        (∀ t ∈ Icc (-π) π, 2-cos θ < S e t ↔ t ∉ Icc a b) ∧
        |a+θ| < δ ∧ |b-θ| < δ ∧
        ∀ t ∈ Icc (-π) π, (|t+θ| ≤ r → C*|t-a| ≤ |2-cos θ-S e t|) ∧
          (|t-θ| ≤ r → C*|t-b| ≤ |2-cos θ-S e t|) := by
  let r := sin θ / 4
  have hs := sin_pos_of_mem_Ioo ht
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,2*r,hr,by positivity,?_⟩
  intro δ hδ
  obtain ⟨η,hη,loc⟩ := close_root ht (lt_min hδ hr)
  filter_upwards [simple_well_persistence ht hc, hc η hη, hc r hr] with e h hval hder
  obtain ⟨a,b,ha,ha',hb,hb',ea,eb,da,db,inner,outer⟩ := h
  have ma : a ∈ Icc (-π) π := ⟨ha.le,by linarith [pi_pos]⟩
  have mb : b ∈ Icc (-π) π := ⟨by linarith [pi_pos],hb'.le⟩
  have cla : |a+θ| < min δ r := by
    have he := (hval a ma).1
    rw [ea,show 2-cos θ-(2-cos a) = cos a-cos θ by ring] at he
    have hh := loc (-a) ⟨by linarith,by linarith⟩ (by rwa [cos_neg])
    rwa [show -a-θ = -(a+θ) by ring, abs_neg] at hh
  have clb : |b-θ| < min δ r := by
    have he := (hval b mb).1
    rw [eb,show 2-cos θ-(2-cos b) = cos b-cos θ by ring] at he
    exact loc b ⟨hb.le,hb'.le⟩ he
  refine ⟨a,b,ha,ha',hb,hb',ea,eb,da,db,inner,outer,
    (lt_min_iff.mp cla).1,(lt_min_iff.mp clb).1,?_⟩
  intro t htm
  have hbound : 4*r ≤ |sin θ| := by rw [abs_of_pos hs]; unfold r; linarith
  constructor
  · intro hleft
    rw [← ea]
    exact comparison (fun s h => (hder s h).2)
      (show 4*r ≤ |sin (-θ)| by rwa [sin_neg,abs_neg]) ma htm
      (by simpa only [sub_neg_eq_add] using (lt_min_iff.mp cla).2.le)
      (by rwa [sub_neg_eq_add])
  · intro hright
    rw [← eb]
    exact comparison (fun s h => (hder s h).2) hbound mb htm
      (lt_min_iff.mp clb).2.le hright

/-- Inverse-slope bounds for use in integral comparisons. -/
theorem gap_bound {S : ℝ → ℝ → ℝ} {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |S e t - (2-cos t)| < δ ∧ ∃ d, HasDerivAt (S e) d t ∧ |d - sin t| < δ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ),
      ∃ a b : ℝ, |a+θ| < δ ∧ |b-θ| < δ ∧
        ∀ t ∈ Icc (-π) π, (|t+θ| ≤ r → C*|t-a| ≤ |2-cos θ-S e t|) ∧
          (|t-θ| ≤ r → C*|t-b| ≤ |2-cos θ-S e t|) := by
  obtain ⟨r,C,hr,hC,h⟩ := simple_gap_bound ht hc
  refine ⟨r,C,hr,hC,?_⟩
  intro δ hδ
  filter_upwards [h δ hδ] with e he
  obtain ⟨a,b,_,_,_,_,_,_,_,_,_,_,rest⟩ := he
  exact ⟨a,b,rest⟩

end PlasmaLean.Circular
