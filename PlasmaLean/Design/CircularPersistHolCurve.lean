/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistExact

/-! # Holomorphic extension of a lifted analytic curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

theorem hol_curve {Y : ℝ → Plane} (a : AnalyticOnNhd ℝ Y univ)
    (per : ∀ t, Y (t+2*π) = Y t + ((2*π,0) : Plane)) :
    ∃ X : ℂ → Angles, (∀ t : ℝ, X t = embedPoint (Y t)) ∧
      (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) ∧ ∀ t : ℝ, AnalyticAt ℂ X t := by
  obtain ⟨f,pf,ef,af⟩ := scalar_extension (fun x => (Y x.1).1-x.1)
    (by intro x; simp [per])
  obtain ⟨g,pg,eg,ag⟩ := scalar_extension (fun x => (Y x.1).2)
    (by intro x; simp [per])
  refine ⟨fun z => (f (z,0) + z,g (z,0)),?_,?_,?_⟩
  · intro t
    simpa [embedPoint,← eq_sub_iff_add_eq] using And.intro (ef (t,0)) (eg (t,0))
  · intro z
    dsimp only
    rw [show (z+2*π,(0:ℂ)) = (z,0) + ((2*π,0):Angles) by simp [Prod.mk_add_mk],
      pf (z,0),pg (z,0)]
    simp [Prod.mk_add_mk,add_assoc]
  · intro t
    have h : AnalyticAt ℝ (fun y : Plane => Y y.1) (t,0) :=
      (a t (mem_univ _)).comp analyticAt_fst
    have u := af (t,0) ((analyticAt_fst.comp h).sub analyticAt_fst)
    have v := ag (t,0) (analyticAt_snd.comp h)
    simp only [embedPoint,Complex.ofReal_zero] at u v
    have w : AnalyticAt ℂ (fun z : ℂ => (z,(0:ℂ))) t :=
      analyticAt_id.prod analyticAt_const
    exact ((u.comp (f := fun z => (z,0)) w).add analyticAt_id).prod (v.comp (f := fun z => (z,0)) w)

end PlasmaLean.Circular.Construction.Flow.Persist
