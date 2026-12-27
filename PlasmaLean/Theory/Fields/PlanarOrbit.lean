/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Closed orbits of planar fields on compact regular levels

A planar version of the fact that a regular compact level component of a first integral is a
closed orbit. Let `V : ℂ → ℂ` be a compactly supported `C¹` field and `Cs ⊆ ℂ` a nonempty compact
set such that every solution of `γ' = V(γ)` starting in `Cs` stays in `Cs`. Suppose `F : ℂ → ℝ`
vanishes on `Cs`, and at every `q ∈ Cs` the field does not vanish and `F` is differentiable with
`DF(q)(i V(q)) ≠ 0` (the level is transverse to the normal direction `i V(q)`). Then some
solution returns to its starting point: `γ α = γ β` with `α < β` (`exists_closed_orbit`).

The proof avoids the flow-box theorem. Near `q ∈ Cs` the quantity `s(w) = Re((w − q) conj V(q))`
increases along solutions at a rate bounded below; a solution passing close to `q` therefore
crosses the line `s = 0` within a fixed time, and on that line near `q` the only zero of `F` is
`q` itself, because `F` restricted to the line `q + λ i V(q)` has nonzero derivative at `λ = 0`
(`local_return`). Covering `Cs` by finitely many such neighbourhoods, a solution observed at
more times than there are neighbourhoods passes twice through the same centre (pigeonhole).
-/

open Complex Set Metric Filter Topology
open scoped NNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PlanarOrbit

/-- `Re((w − q) conj v)`, the coordinate of `w` along `v` from `q`. -/
def sCoord (q v w : ℂ) : ℝ := ((w - q) * (starRingEnd ℂ) v).re

/-- A point on the line `Re((w − q) conj v) = 0` lies on `q + ℝ i v`. -/
theorem eq_add_smul_of_sCoord_eq_zero {q v w : ℂ} (hv : v ≠ 0) (hs : sCoord q v w = 0) :
    w = q + (((w - q) * (starRingEnd ℂ) v).im / Complex.normSq v : ℝ) * (I * v) := by
  have hn : (Complex.normSq v : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hv).ne'
  set z := (w - q) * (starRingEnd ℂ) v with hz
  have hz' : z = (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [sCoord, ← hz] at hs ⊢
    simp [hs]
  have hvv : (starRingEnd ℂ) v * v = (Complex.normSq v : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have key : (w - q) * (Complex.normSq v : ℂ) = (z.im : ℂ) * I * v := by
    rw [← hvv, ← mul_assoc, ← hz, ← hz']
  have : w - q = (z.im : ℂ) * I * v / (Complex.normSq v : ℂ) := by
    rw [eq_div_iff hn, key]
  rw [show w = q + (w - q) by ring, this]
  push_cast
  field_simp

theorem norm_smul_I_mul {lam : ℝ} {v : ℂ} : ‖(lam : ℂ) * (I * v)‖ = |lam| * ‖v‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

variable {V : ℂ → ℂ} {F : ℂ → ℝ} {Cs : Set ℂ}

/-- **Local return.** At a point `q` where `V(q) ≠ 0`, `F(q) = 0` and `DF(q)(i V(q)) ≠ 0`, there
are `δ, η > 0` such that every solution staying in `{F = 0}` that passes within `δ` of `q` at
time `t₀` is at `q` at some time within `η` of `t₀`. -/
theorem local_return {q : ℂ} {M : ℝ} (hM : ∀ w, ‖V w‖ ≤ M) (hVc : Continuous V)
    (hV0 : V q ≠ 0) {F' : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F F' q) (hFq : F q = 0)
    (htr : F' (I * V q) ≠ 0) :
    ∃ δ > 0, ∃ η > 0, ∀ (L : ℝ) (γ : ℝ → ℂ),
      (∀ t ∈ Icc 0 L, HasDerivWithinAt γ (V (γ t)) (Icc 0 L) t) →
      (∀ t ∈ Icc 0 L, F (γ t) = 0) →
      ∀ t₀, 0 ≤ t₀ - η → t₀ + η ≤ L → ‖γ t₀ - q‖ < δ →
        ∃ τ ∈ Icc (t₀ - η) (t₀ + η), γ τ = q := by
  set v := V q with hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hV0
  have hnv : 0 < ‖v‖ ^ 2 := by positivity
  -- the rate of increase of `s` near `q`
  have hrate : ∀ᶠ w in 𝓝 q, ‖v‖ ^ 2 / 2 ≤ (V w * (starRingEnd ℂ) v).re := by
    have hc : Continuous fun w => (V w * (starRingEnd ℂ) v).re := by fun_prop
    have h0 : (V q * (starRingEnd ℂ) v).re = ‖v‖ ^ 2 := by
      rw [← hv, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hc.continuousAt.eventually (Ioi_mem_nhds (by simp only [h0]; linarith)) |>.mono
      fun w hw => le_of_lt hw
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.mp hrate
  -- the only zero of `F` on the line `q + λ i v` near `q`
  have hline : HasDerivAt (fun lam : ℝ => F (q + (lam : ℂ) * (I * v))) (F' (I * v)) 0 := by
    have hl : HasDerivAt (fun lam : ℝ => q + (lam : ℂ) * (I * v)) (I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (I * v)).const_add q
    exact hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hne := hline.eventually_ne (c := F (q + ((0 : ℝ) : ℂ) * (I * v))) htr
  simp only [Complex.ofReal_zero, zero_mul, add_zero, hFq] at hne
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hne)
  set M' := max M 0 + 1 with hM'
  have hM'pos : 0 < M' := by positivity
  set r₂ := min r (ρ * ‖v‖) with hr₂
  have hr₂pos : 0 < r₂ := lt_min hr (mul_pos hρ hvpos)
  set η := r₂ / (2 * M') with hη
  have hηpos : 0 < η := by positivity
  set δ := min (r₂ / 2) (η * ‖v‖ / 2) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, η, hηpos, fun L γ hγ hFγ t₀ h0 hL hnear => ?_⟩
  have hsub : Icc (t₀ - η) (t₀ + η) ⊆ Icc 0 L := Icc_subset_Icc h0 hL
  have hγ' : ∀ t ∈ Icc (t₀ - η) (t₀ + η),
      HasDerivWithinAt γ (V (γ t)) (Icc (t₀ - η) (t₀ + η)) t := fun t ht =>
    (hγ t (hsub ht)).mono hsub
  have hcont : ContinuousOn γ (Icc (t₀ - η) (t₀ + η)) := fun t ht =>
    (hγ' t ht).continuousWithinAt
  have hMbound : ∀ t ∈ Icc (t₀ - η) (t₀ + η), ‖V (γ t)‖ ≤ M' := fun t _ =>
    (hM _).trans (by rw [hM']; linarith [le_max_left M 0])
  -- the solution stays in the ball of radius `r₂` about `q`
  have hball : ∀ t ∈ Icc (t₀ - η) (t₀ + η), ‖γ t - q‖ < r₂ := by
    intro t ht
    have hdist : ‖γ t - γ t₀‖ ≤ M' * η := by
      have ht₀ : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
      rcases le_total t₀ t with h | h
      · have := norm_image_sub_le_of_norm_deriv_le_segment'
          (f := γ) (a := t₀) (b := t₀ + η) (C := M')
          (fun x hx => (hγ' x ⟨by linarith [hx.1], hx.2⟩).mono
            (Icc_subset_Icc (by linarith) le_rfl))
          (fun x hx => hMbound x ⟨by linarith [hx.1], by linarith [hx.2]⟩) t ⟨h, ht.2⟩
        nlinarith [ht.2]
      · have := norm_image_sub_le_of_norm_deriv_le_segment'
          (f := γ) (a := t) (b := t₀) (C := M')
          (fun x hx => (hγ' x ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩).mono
            (Icc_subset_Icc ht.1 (by linarith)))
          (fun x hx => hMbound x ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩) t₀ ⟨h, le_rfl⟩
        rw [norm_sub_rev] at this
        nlinarith [ht.1]
    have hMη : M' * η = r₂ / 2 := by rw [hη]; field_simp
    calc ‖γ t - q‖ ≤ ‖γ t - γ t₀‖ + ‖γ t₀ - q‖ := by
          rw [show γ t - q = (γ t - γ t₀) + (γ t₀ - q) by ring]; exact norm_add_le _ _
      _ < r₂ / 2 + r₂ / 2 := by
          refine add_lt_add_of_le_of_lt (hdist.trans hMη.le) (hnear.trans_le ?_)
          exact min_le_left _ _
      _ = r₂ := by ring
  -- `s ∘ γ − t ‖v‖² / 2` is monotone
  set s : ℝ → ℝ := fun t => sCoord q v (γ t) with hs
  have hsd : ∀ t ∈ Icc (t₀ - η) (t₀ + η),
      HasDerivWithinAt s ((V (γ t) * (starRingEnd ℂ) v).re) (Icc (t₀ - η) (t₀ + η)) t := by
    intro t ht
    have h1 := (hγ' t ht).sub_const q
    have h2 := h1.mul_const ((starRingEnd ℂ) v)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h2 :)
  have hmono : MonotoneOn (fun t => s t - t * (‖v‖ ^ 2 / 2)) (Icc (t₀ - η) (t₀ + η)) := by
    have hD : ∀ t ∈ Icc (t₀ - η) (t₀ + η), HasDerivWithinAt (fun t => s t - t * (‖v‖ ^ 2 / 2))
        ((V (γ t) * (starRingEnd ℂ) v).re - ‖v‖ ^ 2 / 2) (Icc (t₀ - η) (t₀ + η)) t :=
      fun t ht => by
        exact (hsd t ht).sub ((hasDerivAt_mul_const (‖v‖ ^ 2 / 2)).hasDerivWithinAt)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hD t ht).continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).mono interior_subset) (fun t ht => ?_)
    have hb := hball t (interior_subset ht)
    have := hrball _ (mem_ball_iff_norm.mpr (hb.trans_le (min_le_left _ _)))
    linarith
  have hlo : s (t₀ - η) < 0 := by
    have h1 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (show t₀ - η ≤ t₀ by linarith)
    have hs0 : |s t₀| < η * ‖v‖ ^ 2 / 2 := by
      have : |s t₀| ≤ ‖γ t₀ - q‖ * ‖v‖ := by
        simp only [hs, sCoord]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
      calc |s t₀| ≤ ‖γ t₀ - q‖ * ‖v‖ := this
        _ < δ * ‖v‖ := mul_lt_mul_of_pos_right hnear hvpos
        _ ≤ η * ‖v‖ / 2 * ‖v‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hvpos.le
        _ = η * ‖v‖ ^ 2 / 2 := by ring
    simp only at h1
    nlinarith [abs_lt.mp hs0]
  have hhi : 0 < s (t₀ + η) := by
    have h1 := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
      (show t₀ ≤ t₀ + η by linarith)
    have hs0 : |s t₀| < η * ‖v‖ ^ 2 / 2 := by
      have : |s t₀| ≤ ‖γ t₀ - q‖ * ‖v‖ := by
        simp only [hs, sCoord]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
      calc |s t₀| ≤ ‖γ t₀ - q‖ * ‖v‖ := this
        _ < δ * ‖v‖ := mul_lt_mul_of_pos_right hnear hvpos
        _ ≤ η * ‖v‖ / 2 * ‖v‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hvpos.le
        _ = η * ‖v‖ ^ 2 / 2 := by ring
    simp only at h1
    nlinarith [abs_lt.mp hs0]
  -- the crossing time
  have hscont : ContinuousOn s (Icc (t₀ - η) (t₀ + η)) := fun t ht =>
    (hsd t ht).continuousWithinAt
  obtain ⟨τ, hτ, hsτ⟩ := intermediate_value_Icc (show t₀ - η ≤ t₀ + η by linarith) hscont
    ⟨hlo.le, hhi.le⟩
  refine ⟨τ, hτ, ?_⟩
  have hline' := eq_add_smul_of_sCoord_eq_zero hV0 hsτ
  set lam := ((γ τ - q) * (starRingEnd ℂ) v).im / Complex.normSq v with hlam
  by_contra hne'
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply hne'
    rw [hline', h0]
    simp
  have hlamρ : |lam| < ρ := by
    have h1 : ‖γ τ - q‖ = |lam| * ‖v‖ := by
      rw [hline', add_sub_cancel_left, norm_smul_I_mul]
    have h2 := hball τ hτ
    rw [h1] at h2
    have h3 : |lam| * ‖v‖ < ρ * ‖v‖ := h2.trans_le (min_le_right _ _)
    exact lt_of_mul_lt_mul_right h3 hvpos.le
  have := hρball lam (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hlamρ) hlam0
  apply this
  rw [← hline']
  exact hFγ τ (hsub hτ)

/-- **Closed orbit.** A compactly supported `C¹` planar field whose solutions starting in the
compact set `Cs` stay there, and which is transverse on `Cs` to a function `F` vanishing on `Cs`
(`V ≠ 0` and `DF(q)(i V(q)) ≠ 0`), has a solution with `γ α = γ β` for some `α < β`. -/
theorem exists_closed_orbit (hV : ContDiff ℝ 1 V) (hVc : HasCompactSupport V)
    (hC : IsCompact Cs) {w₀ : ℂ} (hw₀ : w₀ ∈ Cs)
    (hV0 : ∀ q ∈ Cs, V q ≠ 0) (hF0 : ∀ q ∈ Cs, F q = 0)
    (hFd : ∀ q ∈ Cs, ∃ F' : ℂ →L[ℝ] ℝ, HasFDerivAt F F' q ∧ F' (I * V q) ≠ 0)
    (hinv : ∀ (L : ℝ) (γ : ℝ → ℂ), 0 ≤ L → γ 0 ∈ Cs →
      (∀ t ∈ Icc 0 L, HasDerivWithinAt γ (V (γ t)) (Icc 0 L) t) → ∀ t ∈ Icc 0 L, γ t ∈ Cs) :
    ∃ γ : ℝ → ℂ, ∃ α β : ℝ, α < β ∧ γ α = γ β ∧
      (∀ t ∈ Icc α β, HasDerivWithinAt γ (V (γ t)) (Icc α β) t) ∧
      ∀ t ∈ Icc α β, γ t ∈ Cs := by
  obtain ⟨M, hM⟩ := hV.continuous.bounded_above_of_compact_support hVc
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hVc one_ne_zero
  have hLR : ∀ q ∈ Cs, ∃ δ > 0, ∃ η > 0, ∀ (L : ℝ) (γ : ℝ → ℂ),
      (∀ t ∈ Icc 0 L, HasDerivWithinAt γ (V (γ t)) (Icc 0 L) t) →
      (∀ t ∈ Icc 0 L, F (γ t) = 0) →
      ∀ t₀, 0 ≤ t₀ - η → t₀ + η ≤ L → ‖γ t₀ - q‖ < δ →
        ∃ τ ∈ Icc (t₀ - η) (t₀ + η), γ τ = q := fun q hq => by
    obtain ⟨F', hF', htr⟩ := hFd q hq
    exact local_return hM hV.continuous (hV0 q hq) hF' (hF0 q hq) htr
  choose! δf hδf ηf hηf hret using hLR
  obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover (fun q => ball q (δf q))
    (fun q hq => ball_mem_nhds q (hδf q hq))
  set E := ∑ q ∈ t, ηf q with hE
  have hηE : ∀ q ∈ t, ηf q ≤ E := fun q hq =>
    Finset.single_le_sum (fun q' hq' => (hηf q' (htC q' hq')).le) hq
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun q hq => (hηf q (htC q hq)).le
  set N := t.card with hN
  set h := 2 * E + 1 with hh
  set L := 2 * E + N * h with hL
  have hL0 : 0 ≤ L := by positivity
  set M' : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hPL : IsPicardLindelof (fun _ => V) (tmin := 0) (tmax := L) ⟨0, ⟨le_rfl, hL0⟩⟩ w₀
      ⟨max M 0 * L, by positivity⟩ 0 M' K :=
    IsPicardLindelof.of_time_independent (fun x _ => (hM x).trans (le_max_left _ _))
      (hK.lipschitzOnWith) (by
        change max M 0 * max (L - 0) (0 - 0) ≤ max M 0 * L - 0
        simp only [sub_zero, sub_self, max_eq_left hL0, le_refl])
  obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change γ 0 = w₀ at hγ0
  have hγC := hinv L γ hL0 (hγ0 ▸ hw₀) hγ
  have hγF : ∀ s ∈ Icc 0 L, F (γ s) = 0 := fun s hs => hF0 _ (hγC s hs)
  set tj : Fin (N + 1) → ℝ := fun j => E + (j : ℕ) * h with htj
  have htj_mem : ∀ j : Fin (N + 1), tj j ∈ Icc 0 L := fun j => by
    have hj : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    refine ⟨by positivity, ?_⟩
    simp only [htj, hL]
    nlinarith [show 0 ≤ h by positivity]
  have hch : ∀ j : Fin (N + 1), ∃ q ∈ t, γ (tj j) ∈ ball q (δf q) := fun j => by
    simpa using hcover (hγC _ (htj_mem j))
  choose g hgt hgb using hch
  have key : ∀ j k : Fin (N + 1), j < k → g j = g k →
      ∃ γ : ℝ → ℂ, ∃ α β : ℝ, α < β ∧ γ α = γ β ∧
        (∀ t ∈ Icc α β, HasDerivWithinAt γ (V (γ t)) (Icc α β) t) ∧
        ∀ t ∈ Icc α β, γ t ∈ Cs := by
    intro j k hjk hg
    set q := g j with hq
    have hqt : q ∈ t := hgt j
    have hηq := hηE q hqt
    have hjk' : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
    have hkN : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := by positivity
    have hh0 : 0 ≤ h := by positivity
    obtain ⟨τ₁, hτ₁, hγτ₁⟩ := hret q (htC q hqt) L γ hγ hγF (tj j)
      (by simp only [htj]; nlinarith) (by simp only [htj, hL]; nlinarith)
      (mem_ball_iff_norm.mp (hgb j))
    obtain ⟨τ₂, hτ₂, hγτ₂⟩ := hret q (htC q hqt) L γ hγ hγF (tj k)
      (by simp only [htj]; nlinarith) (by simp only [htj, hL]; nlinarith)
      (by rw [hg]; exact mem_ball_iff_norm.mp (hgb k))
    have hτ : τ₁ < τ₂ := by
      have h1 := hτ₁.2
      have h2 := hτ₂.1
      simp only [htj] at h1 h2
      nlinarith [hηf q (htC q hqt)]
    have hsub : Icc τ₁ τ₂ ⊆ Icc 0 L := Icc_subset_Icc
      (by have := hτ₁.1; simp only [htj] at this; nlinarith)
      (by have := hτ₂.2; simp only [htj, hL] at this ⊢; nlinarith)
    exact ⟨γ, τ₁, τ₂, hτ, hγτ₁.trans hγτ₂.symm, fun s hs => (hγ s (hsub hs)).mono hsub,
      fun s hs => hγC s (hsub hs)⟩
  let g' : Fin (N + 1) → t := fun j => ⟨g j, hgt j⟩
  obtain ⟨j, k, hne, hgjk⟩ := Fintype.exists_ne_map_eq_of_card_lt g' (by simp [hN])
  have hgjk' : g j = g k := congrArg Subtype.val hgjk
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key j k hlt hgjk'
  · exact key k j hlt hgjk'.symm

end PlanarOrbit

end PlasmaLean.Fields
