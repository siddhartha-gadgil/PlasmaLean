/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardUnique

/-! # Matching an analytic short step to a prescribed solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Picard

abbrev State := ℝ × Plane
def lift (V : ℝ → Plane → Plane) (p : State) : State := (1,V p.1 p.2)

def Tracks (V : ℝ → Plane → Plane) (X : ℝ → Plane) (a b : ℝ) :=
  ∀ t ∈ Icc a b, HasDerivAt X (V t (X t)) t ∧
    AnalyticAt ℝ (Function.uncurry V) (t,X t)

variable {a b : ℝ} {V : ℝ → Plane → Plane} {X : ℝ → Plane}

theorem track_match (h : Tracks V X a b) {u v : ℝ} (hu : u ∈ Icc a b)
    (hv : v ∈ Icc a b) {g : ℝ → State} (zero : g 0 = (u,X u))
    (dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g ((v-u) • lift V (g t)) t) :
    g 1 = (v,X v) := by
  let r := fun t : ℝ => u+t*(v-u)
  let f : ℝ → State := fun t => (r t,X (r t))
  have mem (t) (ht : t ∈ Icc (0:ℝ) 1) : r t ∈ Icc a b := by
    rw [show r t = (1-t) • u + t • v by simp [r]; ring]
    exact convex_Icc a b hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have df (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f ((v-u) • lift V (f t)) t := by
    have dr : HasDerivAt r (v-u) t := by
      simpa [r] using (((hasDerivAt_id' t).mul_const (v-u)).const_add u)
    simpa [lift,Prod.smul_mk,f,Function.comp_def] using dr.prodMk ((h _ (mem t ht)).1.scomp t dr)
  have an (t) (ht : t ∈ Icc (0:ℝ) 1) :
      AnalyticAt ℝ (fun z => (v-u) • lift V z) (f t) :=
    (analyticAt_const (v := v-u)).smul (show AnalyticAt ℝ (lift V) (f t) from
      analyticAt_const.prod (h _ (mem t ht)).2)
  have z : f 0 = g 0 := by simp [f,r,zero]
  have eq := unique (V := fun z => (v-u) • lift V z) z df dg an
  simpa [f,r] using eq.symm

end Picard

end PlasmaLean.Circular.Construction.Flow
