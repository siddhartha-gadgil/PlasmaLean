/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSymmetry
public import PlasmaLean.Design.CircularSlitDeriv
public import PlasmaLean.Design.CircularSlitHol
public import PlasmaLean.Design.CircularSlitJoint


/-! # Analytic tube bounds from slit-domain controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

namespace ComplexMetric

open Real Metric Set Filter Topology Setup

private theorem shiftV {f : ComplexMetric} (per : f.Periodic) (t x y : ℂ) (v : State5) :
    fderiv ℂ (f.V t (x+2*π,y)) (position (v+turn)) =
      fderiv ℂ (f.V t (x,y)) (position v) ∧
    fderiv ℂ (f.V t (x,y+2*π)) (position v) =
      fderiv ℂ (f.V t (x,y)) (position v) := by
  have shifts (p q : ℂ) (w : Angles) :
      f.V t (p+2*π,q) (w+((2*π,0) : Angles)) = f.V t (p,q) w ∧
      f.V t (p,q+2*π) w = f.V t (p,q) w := by
    obtain ⟨a,u⟩ := per.per f.a (by simp) w.1 q
    obtain ⟨b,s⟩ := per.per f.b (by simp) w.1 q
    obtain ⟨c,r⟩ := per.per f.c (by simp) w.1 q
    obtain ⟨e,d⟩ := per.per f.e (by simp) w.1 q
    simp [V,root,disc,level,det,a,u,b,s,c,r,e,d]
  constructor
  · rw [show position (v+turn) = position v + ((2*π,0) : Angles) by simp [position,turn,Setup.momentum],
      ← fderiv_comp_add_right,funext (fun w => (shifts x y w).1)]
  · rw [show f.V t (x,y+2*π) = f.V t (x,y) from funext (fun w => (shifts x y w).2)]

theorem setup_tube {f : ComplexMetric} {g : MetricData} {d : Plan} {u : Setup d} {n : ℕ}
    (ext : f.Extends g) (per : f.Periodic) (eh : u.H = f.H) (ev : u.V = f.V)
    (L : cap n ≤ d.L) (B : cap n ≤ d.B) (M : cap n ≤ d.M) (m : d.m ≤ (cap n)⁻¹)
    (bound : ∀ t ∈ ball (0:ℂ) d.ρ, ∀ z ∈ strip d.s, ∀ v,
      dist v ((u.seed t).state z) ≤ 2*d.r → (t,z,v) ∈ interior (f.region u.a n)) :
    u.Tube u.a := by
  have eH : u.H = f.H := eh
  have eV : u.V = f.V := ev
  have inside {t z v} (a : u.tube t z v) : (t,z,v) ∈ interior (f.region u.a n) :=
    bound t a.1 z a.2.1 v (a.2.2.trans (show d.r/2 ≤ 2*d.r by linarith [d.hr]))
  have ctl {t z v} (a : u.tube t z v) : f.Control u.a n t z v :=
    interior_subset (inside a)
  have twist_eq {t z v} (a : f.Control u.a n t z v) :
      u.twist t z v = f.curvature t z v := by
    unfold twist curvature
    rw [eV,(a.good.deriv a.good.fixed.1 a.good.fixed.2).2]
  constructor
  · unfold hval
    rw [eH]
    exact ⟨fun t z v a => ((ctl a).good.joint (ctl a).jac).1,
      fun t x y v => (per.shifts (f.H t) (t := t) (by simp) x y v).1,
      fun t x y v => (per.shifts (f.H t) (t := t) (by simp) x y v).2,
      fun t x y v a ht hv => (real ext (ctl a).good ht hv).1⟩
  · unfold vval
    rw [eV]
    exact ⟨fun t z v a => ((ctl a).good.joint (ctl a).jac).2.1,
      fun t x y v => (per.shifts (f.V t) (t := t) (by simp) x y v).1,
      fun t x y v => (per.shifts (f.V t) (t := t) (by simp) x y v).2,
      fun t x y v a ht hv => (real ext (ctl a).good ht hv).2.1⟩
  · constructor
    · intro t z v a
      apply ((ctl a).good.joint (ctl a).jac).2.2.congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp (inside a)] with p hp
      exact twist_eq (t := p.1) (z := p.2.1) (v := p.2.2) hp
    · intro t x y v
      unfold twist
      rw [eV,(shiftV per t x y v).1]
      simp [turn]
    · intro t x y v
      unfold twist
      rw [eV,(shiftV per t x y v).2]
    · intro t x y v a ht hv
      rw [twist_eq (ctl a)]
      exact (real ext (ctl a).good ht hv).2.2
  · rw [eH,eV]
    exact fun _ _ _ => ⟨rfl,rfl⟩
  · intro t z v a
    unfold vval
    rw [eH,eV]
    obtain ⟨dh,dv⟩ := (ctl a).good.fixed
    exact ⟨dh,dv,((ctl a).good.deriv dh dv).1⟩
  · intro t z v a
    rw [twist_eq (ctl a)]
    exact ⟨(ctl a).j.le.trans L,(ctl a).p.le.trans L,(ctl a).q.le.trans M⟩
  · intro t x y v a
    rw [twist_eq (ctl a)]
    exact m.trans (ctl a).lower.le
  · intro t z v a
    rw [eH,eV]
    have ctrl (w : State5) (hw : w ∈ ball v d.r) : f.Control u.a n t z w := by
      have le : dist v ((u.seed t).state z) ≤ d.r/2 := a.2.2
      apply interior_subset (bound t a.1 z a.2.1 w _)
      linarith [mem_ball.mp hw,dist_triangle w v ((u.seed t).state z),d.hr]
    have diff (w) (hw) := (ctrl w hw).good.residual (ctrl w hw).jac u.a
    exact ⟨⟨fun w hw => (diff w hw).1.differentiableWithinAt,
        fun w hw => (ctrl w hw).E.le.trans B⟩,
      ⟨fun w hw => (diff w hw).2.differentiableWithinAt,
        fun w hw => (ctrl w hw).R.le.trans B⟩⟩

theorem tube {f : ComplexMetric} {g : MetricData} {d : Settings} {u : Seed d} {n : ℕ}
    (ext : f.Extends g) (per : f.Periodic) (eh : u.H = f.H) (ev : u.V = f.V)
    (L : cap n ≤ d.L) (B : cap n ≤ d.B) (M : cap n ≤ d.M) (m : d.m ≤ (cap n)⁻¹)
    (bound : ∀ t ∈ ball (0:ℂ) d.ρ, ∀ z ∈ strip d.s, ∀ v,
      dist v ((u.seed t).state z) ≤ 2*d.r → (t,z,v) ∈ interior (f.region u.a n)) :
    u.setup.Tube u.a := by
  exact setup_tube (u := u.setup) ext per eh ev L B M m bound

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
