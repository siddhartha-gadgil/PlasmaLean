/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationScale

/-! # A uniform triangular correction in the small-twist scaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem scaled {b e K σ τ s r : ℝ} {f g T : ℂ → ℂ}
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T)
    (pe : 0 ≤ e) (pk : 0 < K) (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) :
    let Ω := shift τ s r
    let γ := s^2 * (|τ|/(4*π))
    Band b (γ*e) f → Band b (γ*e) g → Band b (γ*K) T → γ/K ≤ ‖avg T‖ →
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧ avg ξ = 0 ∧
      Band (b-σ) (normalCost K * e / σ^2) η ∧
      Band (b-2*σ) (48 * tangentCost K * e / σ^4) ξ ∧
      (∀ z : ℂ, |z.im| < b-σ → η (z+Ω) - η z = g z - avg g ∧
        ‖deriv η z‖ ≤ 768*e/σ^3) ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ξ (z+Ω) - ξ z = f z + T z * η z ∧
        ‖deriv ξ z‖ ≤ 384*tangentCost K*e/σ^5 := by
  intro Ω γ h₁ h₂ hT hm
  have pg : 0 < γ := by unfold γ; positivity
  have nz : avg T ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hm)
  obtain ⟨η,ξ,rη,rξ,zξ,n,x,de,dx⟩ := triangular hf ht hs h₁ h₂ hT r₁ r₂ rT nz p u lt
  obtain ⟨bn,bf⟩ := scales pg pe pk hm p u
  refine ⟨η,ξ,rη,rξ,zξ,n.enlarge bn,x.enlarge ?_,?_,?_⟩
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left bf (by norm_num : (0:ℝ) ≤ 48)) (sq_nonneg σ)) ?_
    exact le_of_eq (by ring)
  · intro z hz
    refine ⟨(de z hz).1,(de z hz).2.trans (le_of_eq ?_)⟩
    change 384*(2*(γ*e)/γ)/σ^3 = _
    field_simp
    ring
  intro z hz
  refine ⟨(dx z hz).1,(dx z hz).2.trans ?_⟩
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left bf (by norm_num : (0:ℝ) ≤ 384)) (pow_nonneg p.le 3)) ?_
  exact le_of_eq (by ring)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
