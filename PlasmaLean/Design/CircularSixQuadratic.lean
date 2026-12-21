/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionQuadratic
public import PlasmaLean.Design.CircularSixScaled

/-! # One quadratic reduction of the analytic defect under explicit frame and geometry bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem quadratic_six {b e K σ Ω γ W C J L : ℝ} {f g T : ℂ → ℂ}
    {P : Angles → Angles} {X : ℂ → Angles} {A D : ℂ → Angles →L[ℂ] Angles}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T)
    (pe : 0 ≤ e) (pk : 0 < K) (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b)
    (pw : 0 ≤ W) (pc : 0 ≤ C) (pl : 0 ≤ L) :
    let w := b-2*σ
    Band b (γ*e) f → Band b (γ*e) g → Band b (γ*K) T → γ/K ≤ ‖avg T‖ →
    FrameStep P X A D f g T Ω w (γ*e*C/budget σ) → Vertical A w W →
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧ avg ξ = 0 ∧
      Band (b-σ) (normalCost K * e / (budget σ)^2) η ∧
      Band w (48 * tangentCost K * e / (budget σ)^4) ξ ∧
      (GraphTrace P (update X A ξ η) Ω L →
       (∀ z : ℂ, |z.im| < w →
        ‖P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))‖ ≤ γ*e^2*J/ (budget σ)^8) →
       ∀ z : ℂ, |z.im| < w →
        ‖residual P (update X A ξ η) Ω z‖ ≤ γ*stepCost K L W C J*e^2/ (budget σ)^8) := by
  intro w h₁ h₂ hT hm frame vert
  obtain ⟨η,ξ,rη,rξ,zξ,bη,bξ,dη,dξ⟩ :=
    scaled_six pg lb r₁ r₂ rT pe pk p u lt h₁ h₂ hT hm
  have sub : w ≤ b-σ := by unfold w; linarith
  refine ⟨η,ξ,rη,rξ,zξ,bη,bξ,?_⟩
  intro graph tay z hz
  have wp : 0 < w := sub_pos.mpr lt
  have bd := frame.estimate vert wp pw pl graph bξ.bound (bη.restrict sub).bound
    (fun y hy => dξ y hy) (fun y hy => dη y (hy.trans_le sub)) tay z hz
  obtain ⟨pd,ds,_⟩ := budget_bounds p u
  have pn : 0 < normalCost K := by unfold normalCost; positivity
  have pt : 0 < tangentCost K := by unfold tangentCost; positivity
  refine bd.trans ?_
  calc
    _ = (1+W*(1+L)) * (48*tangentCost K*γ*e^2*C/ (budget σ)^5 +
        normalCost K*γ*e^2*C/ (budget σ)^3 + γ*e^2*J/ (budget σ)^8) := by ring
    _ ≤ (1+W*(1+L)) * (48*tangentCost K*γ*e^2*C/ (budget σ)^8 +
        normalCost K*γ*e^2*C/ (budget σ)^8 + γ*e^2*J/ (budget σ)^8) := by
      gcongr (1+W*(1+L)) * (_ / ?_ + _ / ?_ + _)
      · exact pow_le_pow_of_le_one pd.le (ds.trans u) (by norm_num)
      · exact pow_le_pow_of_le_one pd.le (ds.trans u) (by norm_num)
    _ = _ := by unfold stepCost; ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
