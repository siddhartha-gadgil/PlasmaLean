/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTranslatedFrame

/-! # A translated Newton correction for the canonical return map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem translated_step {P : Angles → Angles} {Z : ℂ → Angles} {C : ℝ}
    {b E M ε σ s Ω γ : ℝ} {f g T X Y D : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (hf : Band b E f) (hg : Band b E g) (ht : Band b M T)
    (hx : Band b M X) (hy : Band b ε Y) (hd : Band b M D)
    (rf : RealLine f) (rg : RealLine g) (rt : RealLine T)
    (rx : RealLine X) (ry : RealLine Y) (rd : RealLine D)
    (ax : avg X = 1) (ay : avg Y = 0) (lo : ∀ x : ℝ, 3/4 ≤ (D x).re)
    (ps : 0 < s) (us : s ≤ 1) (ls : s < b) (small : M*pinCost ε γ s ≤ 1/4)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b)
    (frame : FrameStep P Z (moving Z (fun _ => 1)) (jac P Z) f g T Ω (b-2*σ) C)
    (slopes : ∀ z : ℂ, |z.im| < b-2*σ →
      X z = (deriv Z (z+Ω)).1 ∧ Y z = -(deriv Z (z+Ω)).2 ∧
      D z = (X z)⁻¹ ∧ X z ≠ 0) :
    let L := moving Z (fun _ => 1)
    let V := pinCost (E+E*M) γ σ
    let W := pinCost ε γ σ
    let A := E+M*V
    let B := M+M*W
    ∃ c d : ℂ, ∃ η ξ : ℂ → ℂ, c.im = 0 ∧ d.im = 0 ∧ ‖c‖ ≤ 2*A ∧ ‖d‖ ≤ E ∧
      RealLine η ∧ RealLine ξ ∧ η 0 = 0 ∧ ξ 0 = 0 ∧
      Band (b-σ) (V+2*A*W) η ∧ Band (b-2*σ) (pinCost (A+2*A*B) γ σ) ξ ∧
      update Z L ξ η 0 = Z 0 ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ∀ J : ℝ,
        ‖P (update Z L ξ η z) - (P (Z z) + jac P Z z (L z (ξ z,η z)))‖ ≤ J →
        ‖residual (fun x => P x+(c,d)) (update Z L ξ η) Ω z‖ ≤
          (pinCost (A+2*A*B) γ σ + (V+2*A*W))*C + J := by
  intro L V W A B
  obtain ⟨c,d,η,ξ,rc,rd',bc,bd,rη,rξ,zη,zξ,bη,bξ,ey,ex⟩ :=
    translated_pair pg lb hf hg ht hx hy hd rf rg rt rx ry rd ax ay lo ps us ls small p u lt
  refine ⟨c,d,η,ξ,rc,rd',bc,bd,rη,rξ,zη,zξ,bη,bξ,?_,?_⟩
  · unfold update
    rw [zξ,zη,show ((0,0) : Angles) = 0 from rfl,map_zero,add_zero]
  intro z hz J tay
  have hz' : |z.im| < b-σ := by linarith
  apply frame.translated_remainder hz (bξ.bound z hz) (bη.bound z hz') c d
    (D z) (X z) (Y z) _ (ex z hz) (ey z hz') tay
  obtain ⟨x,y,i,n⟩ := slopes z hz
  rw [i,x,y]
  exact translation_column (x ▸ n) c d

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
