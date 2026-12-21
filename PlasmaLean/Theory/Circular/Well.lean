/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Persistence of the single regular mirror well

Use two half-brackets, reflecting the negative half. Away from the
turning angle the value margin suffices. Only on a compact interior
collar must one control the sign of the derivative.
-/

@[expose] public section
namespace PlasmaLean.Circular
open Real Set Filter Topology

private theorem half {ι : Type*} {l : Filter ι} {S : ι → ℝ → ℝ} {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in l, ∀ t ∈ Icc 0 π,
      |S e t - (2-cos t)| < δ ∧ ∃ d, HasDerivAt (S e) d t ∧ |d - sin t| < δ) :
    ∀ᶠ e in l, ∃ b ∈ Ioo 0 π, S e b = 2-cos θ ∧
      0 < deriv (S e) b ∧
      (∀ t ∈ Icc 0 π, S e t < 2-cos θ ↔ t < b) ∧
      (∀ t ∈ Icc 0 π, 2-cos θ < S e t ↔ b < t) := by
  let u := θ/2
  let v := (θ+π)/2
  have hu : 0 < u := by unfold u; linarith [ht.1]
  have hut : u < θ := by unfold u; linarith [ht.1]
  have htv : θ < v := by unfold v; linarith [ht.2]
  have hv : v < π := by unfold v; linarith [ht.2]
  have huv := hut.trans htv
  have hu' : u ∈ Icc 0 π := ⟨hu.le,(hut.trans ht.2).le⟩
  have hv' : v ∈ Icc 0 π := ⟨(ht.1.trans htv).le,hv.le⟩
  have hlo := strictAntiOn_cos hu' (Ioo_subset_Icc_self ht) hut
  have hhi := strictAntiOn_cos (Ioo_subset_Icc_self ht) hv' htv
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := u) (b := v)).exists_isMinOn
    (nonempty_Icc.mpr huv.le) continuous_sin.continuousOn
  have hm' : 0 < sin m := sin_pos_of_mem_Ioo ⟨hu.trans_le hm.1, hm.2.trans_lt hv⟩
  filter_upwards [hc (cos u-cos θ) (sub_pos.mpr hlo), hc (cos θ-cos v) (sub_pos.mpr hhi),
    hc (sin m) hm'] with e he₁ he₂ he₃
  have inner (t : ℝ) (h : t ∈ Icc 0 π) (ht' : t ≤ u) : S e t < 2-cos θ := by
    linarith [(abs_lt.mp (he₁ t h).1).2, strictAntiOn_cos.antitoneOn h hu' ht']
  have outer (t : ℝ) (h : t ∈ Icc 0 π) (ht' : v ≤ t) : 2-cos θ < S e t := by
    linarith [(abs_lt.mp (he₂ t h).1).1, strictAntiOn_cos.antitoneOn hv' h ht']
  have incl : Icc u v ⊆ Icc 0 π := Icc_subset_Icc hu.le hv.le
  have cont : ContinuousOn (S e) (Icc u v) := by
    intro t h
    obtain ⟨d, hd, _⟩ := (he₃ t (incl h)).2
    exact hd.continuousAt.continuousWithinAt
  have pos (t : ℝ) (h : t ∈ Icc u v) : 0 < deriv (S e) t := by
    obtain ⟨d, hd, hd'⟩ := (he₃ t (incl h)).2
    rw [hd.deriv]
    linarith [(abs_lt.mp hd').1, show sin m ≤ sin t from hmin h]
  have mono := strictMonoOn_of_deriv_pos (convex_Icc _ _) cont
    (by rw [interior_Icc]; exact fun t h => pos t (Ioo_subset_Icc_self h))
  obtain ⟨b, hb, hit⟩ := intermediate_value_Icc huv.le cont
    (show 2-cos θ ∈ Icc (S e u) (S e v) from
      ⟨(inner u hu' le_rfl).le, (outer v hv' le_rfl).le⟩)
  refine ⟨b, ⟨hu.trans_le hb.1, hb.2.trans_lt hv⟩, hit, pos b hb, ?_, ?_⟩
  · intro t h
    rcases lt_or_ge t u with htu | hut'
    · exact iff_of_true (inner t h htu.le) (htu.trans_le hb.1)
    rcases lt_or_ge v t with hvt | htv'
    · exact iff_of_false (outer t h hvt.le).not_gt (hb.2.trans hvt.le).not_gt
    rw [← hit]
    exact mono.lt_iff_lt ⟨hut',htv'⟩ hb
  · intro t h
    rcases lt_or_ge t u with htu | hut'
    · exact iff_of_false (inner t h htu.le).not_gt (htu.le.trans hb.1).not_gt
    rcases lt_or_ge v t with hvt | htv'
    · exact iff_of_true (outer t h hvt.le) (hb.2.trans_lt hvt)
    rw [← hit]
    exact mono.lt_iff_lt hb ⟨hut',htv'⟩

/-- The two roots are simple and the profile is strictly above the threshold
outside the closed well. -/
theorem simple_well_persistence {ι : Type*} {l : Filter ι} {S : ι → ℝ → ℝ} {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in l, ∀ t ∈ Icc (-π) π,
      |S e t - (2-cos t)| < δ ∧ ∃ d, HasDerivAt (S e) d t ∧ |d - sin t| < δ) :
    ∀ᶠ e in l, ∃ a b : ℝ, -π < a ∧ a < 0 ∧ 0 < b ∧ b < π ∧
      S e a = 2-cos θ ∧ S e b = 2-cos θ ∧ deriv (S e) a < 0 ∧ 0 < deriv (S e) b ∧
      (∀ t ∈ Icc (-π) π, S e t < 2-cos θ ↔ t ∈ Ioo a b) ∧
      (∀ t ∈ Icc (-π) π, 2-cos θ < S e t ↔ t ∉ Icc a b) := by
  have hleft := half (S := fun e t => S e (-t)) ht (by
    intro δ hd
    filter_upwards [hc δ hd] with e he
    intro t h
    obtain ⟨hval,d,hder,herr⟩ := he (-t) ⟨neg_le_neg h.2, by linarith [pi_pos, h.1]⟩
    refine ⟨by simpa using hval, d * (-1), hder.comp t (hasDerivAt_neg t), ?_⟩
    rw [sin_neg] at herr
    rw [show d * (-1) - sin t = -(d - -sin t) by ring, abs_neg]
    exact herr)
  have hright := half (S := S) ht (by
    intro δ hd
    filter_upwards [hc δ hd] with e he
    exact fun t h => he t ⟨by linarith [pi_pos, h.1], h.2⟩)
  filter_upwards [hleft, hright, hc 1 one_pos] with e hl hr he
  obtain ⟨c, hcm, ch, cd, cin, cout⟩ := hl
  obtain ⟨b, hbm, bh, bd, bin, bout⟩ := hr
  obtain ⟨d,hd,_⟩ := (he (-c) ⟨neg_le_neg hcm.2.le,by linarith [pi_pos, hcm.1]⟩).2
  have hh : HasDerivAt (fun t => S e (-t)) (d * (-1)) c :=
    hd.comp c (hasDerivAt_neg c)
  rw [hh.deriv] at cd
  refine ⟨-c,b,neg_lt_neg hcm.2,neg_neg_of_pos hcm.1,hbm.1,hbm.2,ch,bh,
    by rw [hd.deriv]; linarith,bd,?_,?_⟩
  · intro t h
    rcases le_total 0 t with hp | hn
    · rw [bin t ⟨hp,h.2⟩, mem_Ioo, and_iff_right (by linarith [hcm.1])]
    have htc := cin (-t) ⟨neg_nonneg.mpr hn,by linarith [h.1]⟩
    rw [neg_neg] at htc
    rw [htc, mem_Ioo, and_iff_left (hn.trans_lt hbm.1)]
    constructor <;> intro ht' <;> linarith
  · intro t h
    rcases le_total 0 t with hp | hn
    · rw [bout t ⟨hp,h.2⟩, mem_Icc, and_iff_right (by linarith [hcm.1]), not_le]
    have htc := cout (-t) ⟨neg_nonneg.mpr hn,by linarith [h.1]⟩
    rw [neg_neg] at htc
    rw [htc, mem_Icc, and_iff_left (hn.trans hbm.1.le), not_le]
    constructor <;> intro ht' <;> linarith

/-- The strict sublevel is one connected interval between the continued mirrors. -/
theorem well_persistence {ι : Type*} {l : Filter ι} {S : ι → ℝ → ℝ} {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in l, ∀ t ∈ Icc (-π) π,
      |S e t - (2-cos t)| < δ ∧ ∃ d, HasDerivAt (S e) d t ∧ |d - sin t| < δ) :
    ∀ᶠ e in l, ∃ a b : ℝ, -π < a ∧ a < 0 ∧ 0 < b ∧ b < π ∧
      S e a = 2-cos θ ∧ S e b = 2-cos θ ∧
      ∀ t ∈ Icc (-π) π, S e t < 2-cos θ ↔ t ∈ Ioo a b := by
  filter_upwards [simple_well_persistence ht hc] with e h
  obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅,h₆,_,_,hi,_⟩ := h
  exact ⟨a,b,h₁,h₂,h₃,h₄,h₅,h₆,hi⟩

end PlasmaLean.Circular
