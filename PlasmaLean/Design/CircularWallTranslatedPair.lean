/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSlopeMean
public import PlasmaLean.Design.CircularWallResponse
public import PlasmaLean.Design.CircularWallPinned
public import PlasmaLean.Design.CircularWallTranslations

/-! # Two pinned rotation equations with horizontal and vertical translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def pinCost (E γ σ : ℝ) := 2*(35389440*(2*E/γ)/σ^7)

/-- The translation columns in the moving frame are (D,Y) and (0,X).
Here Y denotes the negative shifted vertical slope. -/
theorem translated_pair {b E M ε σ s Ω γ : ℝ} {f g T X Y D : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (hf : Band b E f) (hg : Band b E g) (ht : Band b M T)
    (hx : Band b M X) (hy : Band b ε Y) (hd : Band b M D)
    (rf : RealLine f) (rg : RealLine g) (rt : RealLine T)
    (rx : RealLine X) (ry : RealLine Y) (rd : RealLine D)
    (ax : avg X = 1) (ay : avg Y = 0) (lo : ∀ x : ℝ, 3/4 ≤ (D x).re)
    (ps : 0 < s) (us : s ≤ 1) (ls : s < b) (small : M*pinCost ε γ s ≤ 1/4)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) :
    let V := pinCost (E+E*M) γ σ
    let W := pinCost ε γ σ
    let A := E+M*V
    let B := M+M*W
    ∃ c d : ℂ, ∃ η ξ : ℂ → ℂ, c.im = 0 ∧ d.im = 0 ∧ ‖c‖ ≤ 2*A ∧ ‖d‖ ≤ E ∧
      RealLine η ∧ RealLine ξ ∧ η 0 = 0 ∧ ξ 0 = 0 ∧
      Band (b-σ) (V+2*A*W) η ∧ Band (b-2*σ) (pinCost (A+2*A*B) γ σ) ξ ∧
      (∀ z : ℂ, |z.im| < b-σ → η (z+Ω)-η z = g z + d*X z + c*Y z) ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ξ (z+Ω)-ξ z = f z + T z*η z + c*D z := by
  intro V W A B
  have pb := ps.trans ls
  have pw : 0 < b-σ := by linarith
  have sub : b-σ ≤ b := by linarith
  let d := -avg g
  have r : d.im = 0 := by simp [d,avg_real rg]
  have bd : ‖d‖ ≤ E := by simpa [d] using hg.avg_bound pb
  let G := fun z => g z + d*X z
  have gB : Band b (E+E*M) G := hg.add (((Band.const b d).enlarge bd).mul hx)
  have gR : RealLine G := rg.sum ((show RealLine (fun _ => d) from fun _ => r).prod rx)
  have gz : avg G = 0 := by unfold G; rw [hg.avg_affine hx pb,ax]; simp [d]
  obtain ⟨rv,zv,bv,ev⟩ := pinned_six pg lb gB gR
    ((norm_nonneg _).trans (gB.avg_bound pb)) p u (by linarith)
  let v := pinned Ω G
  have pe := (norm_nonneg _).trans (hy.avg_bound pb)
  obtain ⟨rw',zw,bw,ew⟩ := pinned_six pg lb hy ry pe p u (by linarith)
  let w := pinned Ω Y
  have low := translation_mean (sub_pos.mpr ls) (hd.restrict (by linarith : b-s ≤ b))
    (ht.restrict (by linarith)) (pinned_six pg lb hy ry pe ps us ls).2.2.1 lo small
  have aB := (hf.restrict sub).add ((ht.restrict sub).mul bv)
  have bB := (hd.restrict sub).add ((ht.restrict sub).mul bw)
  have aR := rf.sum (rt.prod rv)
  have bR := rd.sum (rt.prod rw')
  obtain ⟨c,rc,bc,zero⟩ := translate_cancel pw aB bB aR bR low
  have cr : RealLine (fun _ => c) := fun _ => rc
  have cb := (Band.const (b-σ) c).enlarge bc
  have tB := aB.add (cb.mul bB)
  obtain ⟨rx',zx,bx,ex⟩ := pinned_six pg lb tB (aR.sum (cr.prod bR))
    ((norm_nonneg _).trans (tB.avg_bound pw)) p u (by linarith)
  rw [show b-σ-σ = b-2*σ by ring] at bx ex
  refine ⟨c,d,fun z => v z+c*w z,_,rc,r,bc,bd,rv.sum (cr.prod rw'),rx',
    by simp [v,w,zv,zw],zx,bv.add (cb.mul bw),bx,?_,?_⟩
  · intro z hz
    have e := ev z hz
    rw [gz] at e
    have j := ew z hz
    rw [ay] at j
    unfold v w G
    unfold G at e
    linear_combination e + c*j
  · intro z hz
    rw [ex z hz,zero]
    unfold v w
    ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
