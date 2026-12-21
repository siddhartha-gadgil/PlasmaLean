/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionEstimate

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

def stepCost (K L W C J : ℝ) :=
  (1+W*(1+L))*((48*tangentCost K + normalCost K)*C + J)

theorem quadratic {b e K σ τ s r W C J L : ℝ} {f g T : ℂ → ℂ}
    {P : Angles → Angles} {X : ℂ → Angles} {A D : ℂ → Angles →L[ℂ] Angles}
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T)
    (pe : 0 ≤ e) (pk : 0 < K) (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b)
    (pw : 0 ≤ W) (pc : 0 ≤ C) (pl : 0 ≤ L) :
    let Ω := shift τ s r
    let γ := s^2 * (|τ|/(4*π))
    let w := b-2*σ
    Band b (γ*e) f → Band b (γ*e) g → Band b (γ*K) T → γ/K ≤ ‖avg T‖ →
    FrameStep P X A D f g T Ω w (γ*e*C/σ) → Vertical A w W →
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧ avg ξ = 0 ∧
      Band (b-σ) (normalCost K * e / σ^2) η ∧
      Band w (48 * tangentCost K * e / σ^4) ξ ∧
      (∀ z : ℂ, |z.im| < w → ‖deriv η z‖ ≤ 768*e/σ^3 ∧
        ‖deriv ξ z‖ ≤ 384*tangentCost K*e/σ^5) ∧
      (GraphTrace P (update X A ξ η) Ω L →
       (∀ z : ℂ, |z.im| < w →
        ‖P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))‖ ≤ γ*e^2*J/σ^8) →
       ∀ z : ℂ, |z.im| < w →
        ‖residual P (update X A ξ η) Ω z‖ ≤ γ*stepCost K L W C J*e^2/σ^8) := by
  intro Ω γ w h₁ h₂ hT hm frame vert
  obtain ⟨η,ξ,rη,rξ,zξ,bη,bξ,dη,dξ⟩ :=
    scaled hf ht hs r₁ r₂ rT pe pk p u lt h₁ h₂ hT hm
  have sub : w ≤ b-σ := by unfold w; linarith
  refine ⟨η,ξ,rη,rξ,zξ,bη,bξ,fun z hz => ⟨(dη z (hz.trans_le sub)).2,(dξ z hz).2⟩,?_⟩
  intro graph tay z hz
  have wp : 0 < w := sub_pos.mpr lt
  have bd := frame.estimate vert wp pw pl graph bξ.bound (bη.restrict sub).bound
    (fun y hy => (dξ y hy).1) (fun y hy => (dη y (hy.trans_le sub)).1) tay z hz
  have pg : 0 < γ := by unfold γ; positivity
  have pn : 0 < normalCost K := by unfold normalCost; positivity
  have pt : 0 < tangentCost K := by unfold tangentCost; positivity
  refine bd.trans ?_
  calc
    _ = (1+W*(1+L)) * (48*tangentCost K*γ*e^2*C/σ^5 +
        normalCost K*γ*e^2*C/σ^3 + γ*e^2*J/σ^8) := by ring
    _ ≤ (1+W*(1+L)) * (48*tangentCost K*γ*e^2*C/σ^8 +
        normalCost K*γ*e^2*C/σ^8 + γ*e^2*J/σ^8) := by
      gcongr (1+W*(1+L)) * (_ / ?_ + _ / ?_ + _)
      · exact pow_le_pow_of_le_one p.le u (by norm_num)
      · exact pow_le_pow_of_le_one p.le u (by norm_num)
    _ = _ := by unfold stepCost; ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
