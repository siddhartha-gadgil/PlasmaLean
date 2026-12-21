/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationAdjust
public import PlasmaLean.Design.CircularSixInverse

/-! # The triangular correction on two successively narrower strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem triangular_six {b A M σ Ω γ : ℝ} {f g T : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (h₁ : Band b A f) (h₂ : Band b A g) (hT : Band b M T)
    (r₁ : RealLine f) (r₂ : RealLine g) (rT : RealLine T) (nz : avg T ≠ 0)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) :
    let V := 35389440*(2*A/γ)/σ^7
    let N := V + (A + M*V)/‖avg T‖
    let F := A + M*N
    ∃ η ξ : ℂ → ℂ, RealLine η ∧ RealLine ξ ∧ avg ξ = 0 ∧
      Band (b-σ) N η ∧ Band (b-2*σ) (35389440*(F/γ)/σ^7) ξ ∧
      (∀ z : ℂ, |z.im| < b-σ → η (z+Ω) - η z = g z - avg g ∧
        ‖deriv η z‖ ≤ 990904320*(2*A/γ)/σ^8) ∧
      ∀ z : ℂ, |z.im| < b-2*σ → ξ (z+Ω) - ξ z = f z + T z * η z ∧
        ‖deriv ξ z‖ ≤ 990904320*(F/γ)/σ^8 := by
  intro V N F
  have pb : 0 < b := by linarith
  have pa := (norm_nonneg _).trans (h₂.avg_bound pb)
  have pm := (norm_nonneg _).trans (hT.avg_bound pb)
  let G := fun z => g z + -(avg g) * 1
  have bg : Band b (2*A) G := by
    simp only [G,mul_one]
    apply (h₂.add (Band.const b (-avg g))).enlarge
    rw [norm_neg]
    linarith [h₂.avg_bound pb]
  have zg : avg G = 0 := by
    unfold G
    rw [h₂.avg_affine (Band.const b 1) pb,avg_one]
    ring
  have rg : RealLine G := fun x => by simp [G,r₂ x,avg_real r₂]
  let v := solve Ω G
  obtain ⟨bv,_,rv,ev⟩ := cohomology_six pg lb bg (by positivity) zg p u (by linarith)
  have red : b-σ ≤ b := by linarith
  obtain ⟨c,rc,bc,zero⟩ := adjust (by linarith : 0 < b-σ)
    (h₁.restrict red) bv (hT.restrict red) r₁ (rv rg) rT nz
  let η := fun z => v z + c
  have bn : Band (b-σ) N η :=
    (bv.add (Band.const _ c)).enlarge (add_le_add_right bc _)
  have rn : RealLine η := RealLine.sum (f := v) (g := fun _ => c) (rv rg) (fun _ => rc)
  have bf := (h₁.restrict red).add ((hT.restrict red).mul bn)
  have pf := (norm_nonneg _).trans (bf.avg_bound (by linarith))
  obtain ⟨bx,zx,rx,ex⟩ := cohomology_six pg lb bf pf zero p u (by linarith)
  rw [show b-σ-σ = b-2*σ by ring] at bx ex
  refine ⟨η,_,rn,rx (r₁.sum (rT.prod rn)),zx,bn,bx,?_,ex⟩
  intro z hz
  obtain ⟨eq,bd⟩ := ev z hz
  constructor
  · change v _ + c - (v z + c) = _
    rw [add_sub_add_right_eq_sub]
    exact eq.trans (by simp [G,sub_eq_add_neg])
  · unfold η
    rw [deriv_add_const]
    exact bd

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
