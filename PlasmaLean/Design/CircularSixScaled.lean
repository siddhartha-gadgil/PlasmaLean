/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixPair
public import PlasmaLean.Design.CircularSixBudget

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

theorem scaled_six {b e K σ Ω γ : ℝ} {f g T : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T)
    (pe : 0 ≤ e) (pk : 0 < K) (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) :
    Band b (γ*e) f → Band b (γ*e) g → Band b (γ*K) T → γ/K ≤ ‖avg T‖ →
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧ avg ξ = 0 ∧
      Band (b-σ) (normalCost K * e / (budget σ)^2) η ∧
      Band (b-2*σ) (48 * tangentCost K * e / (budget σ)^4) ξ ∧
      (∀ z : ℂ, |z.im| < b-σ → η (z+Ω) - η z = g z - avg g) ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ξ (z+Ω) - ξ z = f z + T z * η z := by
  intro h₁ h₂ hT hm
  have nz : avg T ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hm)
  obtain ⟨η,ξ,rη,rξ,zξ,n,x,de,dx⟩ := triangular_six pg lb h₁ h₂ hT r₁ r₂ rT nz p u lt
  obtain ⟨pd,ds,c,_⟩ := budget_bounds p u
  obtain ⟨bn,bf⟩ := scales pg pe pk hm pd (ds.trans u)
  let V := 35389440*(2*(γ*e)/γ)/σ^7
  let N := V + (γ*e + γ*K*V)/‖avg T‖
  have v : V ≤ 48*(2*(γ*e)/γ)/(budget σ)^2 := by
    unfold V
    rw [mul_div_right_comm,mul_div_right_comm 48]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  have en : N ≤ normalCost K * e / (budget σ)^2 := by
    refine le_trans ?_ bn
    unfold N
    gcongr
  refine ⟨η,ξ,rη,rξ,zξ,n.enlarge en,x.enlarge ?_,fun z hz => (de z hz).1,
    fun z hz => (dx z hz).1⟩
  have ef : (γ*e + γ*K*N)/γ ≤ tangentCost K * e / (budget σ)^2 := by
    refine le_trans ?_ bf
    unfold N
    gcongr
  rw [mul_div_right_comm]
  refine le_trans (mul_le_mul c ef (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
