/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDistance

/-! # Local uniqueness of a pinned translated curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem CanonicalData.restrict {P : Angles → Angles} {X : ℂ → Angles} {Ω b M ε e J R t : ℝ}
    (h : CanonicalData P X Ω b M ε e J R) (le : t ≤ b) :
    CanonicalData P X Ω t M ε e J R := by
  refine ⟨⟨h.one,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,h.periods,h.real,h.two,h.pj,h.pr,
    ?_,?_,?_,?_⟩ <;> intro z hz
  · exact h.hol z (hz.trans_le le)
  · exact h.ret z (hz.trans_le le)
  · exact h.regular z (hz.trans_le le)
  · exact h.nonzero z (hz.trans_le le)
  · exact h.tangent z (hz.trans_le le)
  · exact h.density z (hz.trans_le le)
  · exact h.angleInv z (hz.trans_le le)
  · exact h.densityInv z (hz.trans_le le)
  · exact h.derivative z (hz.trans_le le)
  · exact h.transport z (hz.trans_le le)
  · exact h.variation z (hz.trans_le le)
  · exact h.slope z (hz.trans_le le)
  · exact h.tube z (hz.trans_le le)
  · exact h.shear z (hz.trans_le le)
  · exact h.small z (hz.trans_le le)

theorem wall_unique {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
    (pe' : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε γ s ≤ 1/4) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P : Angles → Angles} {X Y : ℂ → Angles} {a w : Angles}
      {Ω b e J R σ δ : ℝ},
      (∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖) → Irrational (Ω/(2*π)) →
      CanonicalData P X Ω (b+6*σ) M ε e J R → s < b → 0 < σ → σ ≤ 1 →
      RealPair a → Y 0 = X 0 → (∀ z : ℂ, |z.im| < b+6*σ → DifferentiableAt ℂ Y z) →
      Periods P Y (fun _ => 1) → Reality P Y (fun _ => 1) →
      (∀ z : ℂ, |z.im| < b+6*σ → P (X z)+a = X (z+Ω)) →
      (∀ z : ℂ, |z.im| < b+6*σ → P (Y z)+w = Y (z+Ω)) →
      (∀ z : ℂ, |z.im| < b+6*σ → ‖Y z-X z‖ ≤ δ) → δ ≤ R → 0 ≤ δ →
      wallMove M K*J*δ ≤ σ^42/2^44 →
      w = a ∧ ∀ z : ℂ, |z.im| < b → Y z = X z := by
  obtain ⟨K,hk,improve⟩ := wall_distance hm pg pe' sm ps us small
  refine ⟨K,hk,?_⟩
  intro P X Y a w Ω b e J R σ δ lb irr h ls p u ra pin hol per real eqX eqY close fits pd tiny
  have pb := ps.trans ls
  have bound (n : ℕ) (z : ℂ) (hz : |z.im| < width b σ n) :
      ‖Y z-X z‖ ≤ wallErr δ n := by
    induction n generalizing z with
    | zero => simpa [wallErr] using close z (by simpa [width,cut] using hz)
    | succ n ih =>
      have pc := cut_pos p n
      have uc := (cut_le p n).trans u
      have high : width b σ n ≤ b+6*σ := by unfold width; linarith [cut_le p n]
      have low : b ≤ width b σ n := by unfold width; linarith
      have fit : wallErr δ n ≤ R :=
        (div_le_self pd (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans fits
      rw [width_next] at hz
      have step := improve lb irr (h.restrict high) (ls.trans_le low) pc uc
        (by unfold width; linarith) ra pin (fun t ht => hol t (ht.trans_le high)) per real
        (fun t ht => eqX t (ht.trans_le high)) (fun t ht => eqY t (ht.trans_le high))
        ih fit z (by linarith)
      have pj := h.pj
      have pk : 0 < K := by linarith
      refine step.trans (le_trans ?_ (wall_schedule pd p tiny n))
      apply div_le_div_of_nonneg_left (by unfold wallMove; positivity) (by positivity)
      exact pow_le_pow_of_le_one pc.le uc (by norm_num : 21 ≤ 42)
  have same (z : ℂ) (hz : |z.im| < b) : Y z = X z := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto (wallErr_tendsto δ) (Eventually.of_forall fun n =>
      bound n z (by unfold width; linarith [cut_pos p n]))
  refine ⟨?_,same⟩
  have h0 : |(0:ℂ).im| < b+6*σ := by simp; positivity
  have q := eqY 0 h0
  rw [pin,same _ (by simpa using pb),← eqX 0 h0] at q
  exact add_left_cancel q

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
