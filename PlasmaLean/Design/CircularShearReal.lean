/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearVertical
public import PlasmaLean.Design.CircularShearSign
public import PlasmaLean.Design.CircularShearTwist

/-! # Reality and signed torsion from the real twist map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} {Ω b M : ℝ}
variable {τ s r d e γ c : ℝ} {E : Plane → Plane}

theorem Trial.signed (g : InvariantGraph τ s r E) (input : CircleInput τ s r E)
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x))
    (pos : ∀ x : Plane, x.2 ∈ Ioo 1 5 → 0 < (q (embedPoint x)).re ∧ (q (embedPoint x)).im = 0)
    (vert : ∀ x I, I ∈ Icc (1:ℝ) 5 → c ≤ Real.sign τ * deriv (fun t => (twistStep τ s E (x,t)).1) I)
    (pc : 0 < c) (pb : 0 < b) (md : d ≤ 1/4)
    (x : Trial P X q g.H (fun t => r+g.V t) Ω γ M b d e)
    (h : Geometry P X q Ω b M) :
    Reality P X q ∧ ∀ t : ℝ, c/M^3 ≤ Real.sign τ * (torsion P X q Ω t).re := by
  have near := (x.weaken md).near pb
  have inside (t : ℝ) : (X t).2.re ∈ Ioo (1:ℝ) 5 := by
    have bd := (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans (near.1 t))
    simp only [Prod.snd_sub,embedPoint,Complex.ofReal_re,Complex.sub_re] at bd
    have act : r + g.V t ∈ Icc (3/2:ℝ) (9/2) := g.action input.2.2.1 t
    constructor <;> linarith [act.1,act.2,(abs_le.mp bd).1,(abs_le.mp bd).2]
  have low (t : ℝ) : 0 < (deriv X t).1.re := by
    have bd := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans (near.2 t))
    simp only [Prod.fst_sub,embedPoint,Complex.ofReal_re,Complex.sub_re] at bd
    linarith [(abs_le.mp bd).1,(g.slope t).1]
  have density (t : ℝ) : 0 < (q (X t)).re ∧ (q (X t)).im = 0 := by
    rw [(x.real t).embed]
    exact pos _ (inside t)
  have V (t : ℝ) : RealPair (jac P X t (0,1)) ∧
      c ≤ Real.sign τ * (jac P X t (0,1)).1.re := by
    have dp := h.ret t (by simp [pb])
    unfold jac
    rw [(x.real t).embed] at dp ⊢
    obtain ⟨a,v⟩ := real_vertical agree _ _ (inside t) dp
    exact ⟨a,by rw [v]; exact vert _ _ (Ioo_subset_Icc_self (inside t))⟩
  have re : Reality P X q := by
    refine ⟨x.real,fun t => real_tangent x.real t (x.hol _ (by simp [pb])),?_,
      fun t => (density t).2,fun t => (V t).1⟩
    intro t
    rw [(x.real t).embed,agree _ (Ioo_subset_Icc_self (inside t))]
    simp [RealPair,embedPoint]
  exact ⟨re,h.shear_signed re pb low (fun t => (density t).1) pc (fun t => (V t).2)⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
