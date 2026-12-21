/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidInteger
public import PlasmaLean.Design.CircularRigidChart
public import PlasmaLean.Design.CircularRigidPolar

/-! # Comparison in a twist chart without assuming either lifted return identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace TwistChart
variable {P : Plane → Plane} {Ω : ℝ} {d : TwistChart P Ω} {Z Y : ℝ → Plane}

theorem Lift.step (l : d.Lift Z) (inv : ∀ t, P (Z t) = Z (t+Ω)) :
    ∀ t, (d.R (l.X t,l.I t)).1 = l.X (t+Ω) := by
  apply lift_agrees l.cx _ l.degree _ (fun t => d.near _ _ (l.inside t))
  · exact d.cont.fst.comp_continuous (l.cx.prodMk l.ci) (fun t => ⟨trivial,l.inside t⟩)
  · intro t
    apply d.angle _ _ _ _ (l.inside t) (l.inside _)
    rw [← d.action _ _ (l.inside t),← l.chart,← l.chart,inv]

def compare (l : d.Lift Z) (m : d.Lift Y) (inv : ∀ t, P (Z t) = Z (t+Ω))
    (inv' : ∀ t, P (Y t) = Y (t+Ω)) (ay : AnalyticOnNhd ℝ Y univ)
    (py : Function.Periodic Y (2*π)) (sy : StrictMono m.X) : Comparison P Z Ω := by
  refine ⟨Y,ay,py,inv',l.X,m.X,l.cx,m.cx,sy,l.degree,m.degree,?_⟩
  intro a b e e'
  rw [← l.step inv,← m.step inv',e] at e'
  rw [l.chart,m.chart,e,d.separate _ (l.inside a) (m.inside b) e']

end TwistChart

end PlasmaLean.Circular.Construction.Flow
