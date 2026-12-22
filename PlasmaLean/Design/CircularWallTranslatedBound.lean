/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallKernel

/-! # Bounds for every pinned solution of the translated equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem translated_bound {b E M ε σ s Ω γ : ℝ} {f g T X Y D : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (hf : Band b E f) (hg : Band b E g) (ht : Band b M T)
    (hx : Band b M X) (hy : Band b ε Y) (hd : Band b M D)
    (rf : RealLine f) (rg : RealLine g) (rt : RealLine T)
    (rx : RealLine X) (ry : RealLine Y) (rd : RealLine D)
    (ax : avg X = 1) (ay : avg Y = 0) (lo : ∀ x : ℝ, 3/4 ≤ (D x).re)
    (ps : 0 < s) (us : s ≤ 1) (ls : s < b) (small : M*pinCost ε γ s ≤ 1/4)
    (irr : Irrational (Ω/(2*π))) (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b)
    {c d : ℂ} {η ξ : ℂ → ℂ} (be : Based b η) (bx : Based b ξ)
    (ey : ∀ z : ℂ, |z.im| < b → η (z+Ω)-η z = g z + d*X z + c*Y z)
    (ex : ∀ z : ℂ, |z.im| < b → ξ (z+Ω)-ξ z = f z + T z*η z + c*D z) :
    let V := pinCost (E+E*M) γ σ
    let W := pinCost ε γ σ
    let A := E+M*V
    let B := M+M*W
    ‖c‖ ≤ 2*A ∧ ‖d‖ ≤ E ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ‖η z‖ ≤ V+2*A*W ∧ ‖ξ z‖ ≤ pinCost (A+2*A*B) γ σ := by
  intro V W A B
  obtain ⟨c',d',η',ξ',_,_,bc,bd,_,_,zη,zξ,bη,bξ,ey',ex'⟩ :=
    translated_pair pg lb hf hg ht hx hy hd rf rg rt rx ry rd ax ay lo ps us ls small p u lt
  have pb := ps.trans ls
  have pe := (norm_nonneg _).trans (hy.avg_bound pb)
  have low := translation_mean (sub_pos.mpr ls) (hd.restrict (by linarith : b-s ≤ b))
    (ht.restrict (by linarith)) (pinned_six pg lb hy ry pe ps us ls).2.2.1 lo small
  obtain ⟨_,pin,bw,ew⟩ := pinned_six pg lb hy ry pe p u (by linarith)
  have sub : b-2*σ ≤ b := by linarith
  have sub' : b-2*σ ≤ b-σ := by linarith
  have h₁ : Based (b-2*σ) (fun z => η z-η' z) :=
    Based.sub ⟨fun z hz => be.hol z (hz.trans_le sub),be.per,be.pin⟩
      ⟨(bη.restrict sub').hol,bη.per,zη⟩
  have h₂ : Based (b-2*σ) (fun z => ξ z-ξ' z) :=
    Based.sub ⟨fun z hz => bx.hol z (hz.trans_le sub),bx.per,bx.pin⟩ ⟨bξ.hol,bξ.per,zξ⟩
  have nz := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) low)
  obtain ⟨hc,hd',zero⟩ := translated_kernel (c := c-c') (d := d-d') (sub_pos.mpr lt) irr
    (hx.restrict sub) (hy.restrict sub) (hd.restrict sub) (ht.restrict sub) ax ay
    (bw.restrict sub') pin (fun z hz => by rw [ew z (hz.trans_le sub'),ay,sub_zero]) nz h₁ h₂
    (fun z hz => by linear_combination ey z (hz.trans_le sub) - ey' z (hz.trans_le sub'))
    (fun z hz => by linear_combination ex z (hz.trans_le sub) - ex' z hz)
  rw [sub_eq_zero.mp hc,sub_eq_zero.mp hd']
  refine ⟨bc,bd,?_⟩
  intro z hz
  rw [sub_eq_zero.mp (zero z hz).1,sub_eq_zero.mp (zero z hz).2]
  exact ⟨bη.bound z (hz.trans_le sub'),bξ.bound z hz⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
