/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInvariant

/-! # Orientation of a pinned graph and its return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries



theorem WallTrial.action_graph {P : Angles → Angles} {X : ℂ → Angles} {v : Angles}
    {r β b d : ℝ} {F : Plane → Plane}
    (h : WallTrial P (flatLaunch r) X v (2*π*β) b d 0) (pb : 0 < b) (sm : d ≤ 1/4)
    (agree : ∀ x, P (embedPoint x) = embedPoint (F x)) :
    let Y := fun t : ℝ => ((X t).1.re,(X t).2.re)
    ContDiff ℝ 2 Y ∧ (∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) ∧
      (∀ t, |(Y t).2-r| ≤ d) ∧ (∀ t, 0 < deriv (fun s => (Y s).1) t) ∧
      ∀ t, 0 < deriv (fun s => (F (Y s)).1) t := by
  intro Y
  have op : IsOpen {z : ℂ | |z.im| < b} := isOpen_lt Complex.continuous_im.abs continuous_const
  have dx : DifferentiableOn ℂ X {z : ℂ | |z.im| < b} :=
    fun z hz => (h.hol z hz).differentiableWithinAt
  have ax (t : ℝ) : AnalyticAt ℂ X t := dx.analyticAt (op.mem_nhds (by simp [pb]))
  obtain ⟨reg,per,_⟩ := Persist.trace_regular (fun t => (ax t).differentiableAt) ax h.periods.curve
  have pos (t : ℝ) : 0 < deriv (fun s => (Y s).1) t := by
    have du : HasDerivAt (fun z => (X z).1) (deriv X t).1 (t:ℂ) :=
      (ax t).differentiableAt.hasDerivAt.fst
    have d' : HasDerivAt (fun s => (Y s).1) (deriv X t).1.re t := du.real_of_complex
    have bound := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans
      (h.slope t (by simpa using pb)))
    simp only [flatLaunch_deriv,Prod.fst_sub,Complex.sub_re,Complex.one_re] at bound
    rw [d'.deriv]
    linarith [(abs_le.mp bound).1]
  refine ⟨reg,per,?_,pos,?_⟩
  · intro t
    simpa [Y,flatLaunch] using (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans
      (h.near t (by simpa using pb)))
  · intro t
    have e : (fun s => (F (Y s)).1) =
        (fun s => (Y (s+2*π*β)).1 + 2*π*(-v.1.re/(2*π))) :=
      funext fun s => congrArg Prod.fst ((h.real_graph pb sm agree).2.2.2.2 s)
    rw [e,deriv_add_const,deriv, fderiv_comp_add_right (f := fun s => (Y s).1)]
    exact pos _

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
