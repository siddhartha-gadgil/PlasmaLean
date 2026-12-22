/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixScaled

/-! # A pinned solution of the rotation cohomological equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


def pinned (Ω : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  solve Ω (fun w => f w + -(avg f) * 1) z - solve Ω (fun w => f w + -(avg f) * 1) 0

theorem pinned_six {b E σ Ω γ : ℝ} {f : ℂ → ℂ}
    (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (h : Band b E f) (re : RealLine f) (pe : 0 ≤ E)
    (p : 0 < σ) (u : σ ≤ 1) (lt : σ < b) :
    RealLine (pinned Ω f) ∧ pinned Ω f 0 = 0 ∧
      Band (b-σ) (2*(35389440*(2*E/γ)/σ^7)) (pinned Ω f) ∧
      ∀ z : ℂ, |z.im| < b-σ → pinned Ω f (z+Ω) - pinned Ω f z = f z - avg f := by
  have pb := p.trans lt
  let G := fun z => f z + -(avg f) * 1
  have bg : Band b (2*E) G := by
    simp only [G,mul_one]
    apply (h.add (Band.const b (-avg f))).enlarge
    rw [norm_neg,two_mul]
    exact add_le_add le_rfl (h.avg_bound pb)
  have zg : avg G = 0 := by
    unfold G
    rw [h.avg_affine (Band.const b 1) pb,avg_one]
    ring
  have rg : RealLine G := fun x => by simp [G,re x,avg_real re]
  obtain ⟨bv,_,rv,ev⟩ := cohomology_six pg lb bg (by positivity) zg p u lt
  let v := solve Ω G
  have vr : RealLine v := rv rg
  have rz : (v 0).im = 0 := by simpa using vr 0
  have eq : pinned Ω f = fun z => v z + -v 0 := funext fun _ => sub_eq_add_neg _ _
  rw [eq]
  refine ⟨fun x => by simp [vr x,rz],add_neg_cancel _,?_,?_⟩
  · apply (bv.add (Band.const _ (-v 0))).enlarge
    rw [norm_neg,two_mul (35389440*(2*E/γ)/σ^7)]
    exact add_le_add le_rfl (bv.bound 0 (by simpa using sub_pos.mpr lt))
  · intro z hz
    rw [add_sub_add_right_eq_sub]
    exact (ev z hz).1.trans (by simp [G,sub_eq_add_neg])

end PlasmaLean.Circular.Construction.Flow.RotationSeries
