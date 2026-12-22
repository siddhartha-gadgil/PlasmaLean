/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCompare

/-! # Real graph of a pinned trial launched at a constant action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries


def flatLaunch (r : ℝ) (z : ℂ) : Angles := (z,r)

theorem flatLaunch_deriv (r : ℝ) (z : ℂ) : deriv (flatLaunch r) z = (1,0) :=
  ((hasDerivAt_id' z).prodMk (hasDerivAt_const z (r:ℂ))).deriv

theorem WallTrial.real_graph {P : Angles → Angles} {X : ℂ → Angles} {v : Angles}
    {r β b d : ℝ} {F : Plane → Plane}
    (h : WallTrial P (flatLaunch r) X v (2*π*β) b d 0) (pb : 0 < b) (sm : d ≤ 1/4)
    (agree : ∀ x, P (embedPoint x) = embedPoint (F x)) :
    let U := fun t : ℝ => (X t).1.re
    let V := fun t : ℝ => (X t).2.re
    Function.Injective U ∧ Continuous V ∧ Function.Periodic V (2*π) ∧ V 0 = r ∧
      ∀ t, F (U t,V t) = (U (t+2*π*β) + 2*π*(-v.1.re/(2*π)), V (t+2*π*β) + (-v.2.re)) := by
  intro U V
  have hol (t : ℝ) := h.hol t (by simpa using pb)
  have inc : StrictMono U := by
    apply strictMono_of_deriv_pos
    intro t
    have dx : HasDerivAt (fun z => (X z).1) (deriv X t).1 (t:ℂ) :=
      (hol t).hasDerivAt.fst
    have du : HasDerivAt U (deriv X t).1.re t := dx.real_of_complex
    have bound := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans
      (h.slope t (by simpa using pb)))
    simp only [flatLaunch_deriv,Prod.fst_sub,Complex.sub_re,Complex.one_re] at bound
    rw [du.deriv]
    linarith [(abs_le.mp bound).1]
  refine ⟨inc.injective,?_,?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    have dx : HasDerivAt (fun z => (X z).2) (deriv X t).2 (t:ℂ) :=
      (hol t).hasDerivAt.snd
    exact dx.real_of_complex.continuousAt
  · intro t
    simp [V,h.periods.curve]
  · simp [V,h.pin,flatLaunch]
  · intro t
    have eq := h.exact_return (z := (t:ℂ)) (by simpa using pb)
    have e : X t = embedPoint (U t,V t) := (h.real t).embed
    rw [e,agree,← Complex.ofReal_add] at eq
    have x := congrArg (fun a : Angles => a.1.re) eq
    have y := congrArg (fun a : Angles => a.2.re) eq
    simp only [Prod.fst_add,Prod.snd_add,Complex.add_re,embedPoint,Complex.ofReal_re] at x y
    refine Prod.ext ?_ ?_
    · rw [mul_div_cancel₀ _ two_pi_pos.ne']
      exact eq_sub_iff_add_eq.mpr x
    · exact eq_sub_iff_add_eq.mpr y

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
