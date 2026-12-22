/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeHolJoint

/-! # Analytic identities for the moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}



theorem Periodic.shifts (s : S.Periodic) (a b : ℂ) (w : Angles) :
    S.H (a+2*π,b) (w+((2*π,0):Angles)) = S.H (a,b) w ∧
    S.V (a+2*π,b) (w+((2*π,0):Angles)) = S.V (a,b) w ∧
    S.H (a,b+2*π) w = S.H (a,b) w ∧ S.V (a,b+2*π) w = S.V (a,b) w := by
  obtain ⟨i,u⟩ := s.f.per S.f.a (by simp) w.1 b
  obtain ⟨j,v⟩ := s.f.per S.f.b (by simp) w.1 b
  obtain ⟨k,r⟩ := s.f.per S.f.c (by simp) w.1 b
  obtain ⟨l,d⟩ := s.f.per S.f.e (by simp) w.1 b
  obtain ⟨p,q⟩ := s.P w.1 b
  obtain ⟨m,n⟩ := s.Q w.1 b
  simp [H,V,ComplexMetric.relativeH,ComplexMetric.relativeV,ComplexMetric.H,ComplexMetric.V,
    ComplexMetric.root,ComplexMetric.disc,ComplexMetric.level,ComplexMetric.det,i,u,j,v,k,r,l,d,p,q,m,n]

theorem Comparison.shifts (d : S.Comparison T q x y D A B J Q)
    (s : S.Periodic) (k : T.Periodic) (u a b : ℂ) (w : Angles) :
    d.pair.setup.H u (a+2*π,b) (w+((2*π,0):Angles)) = d.pair.setup.H u (a,b) w ∧
    d.pair.setup.V u (a+2*π,b) (w+((2*π,0):Angles)) = d.pair.setup.V u (a,b) w ∧
    d.pair.setup.H u (a,b+2*π) w = d.pair.setup.H u (a,b) w ∧
    d.pair.setup.V u (a,b+2*π) w = d.pair.setup.V u (a,b) w := by
  obtain ⟨i,j,l,m⟩ := s.shifts a b w
  obtain ⟨i',j',l',m'⟩ := k.shifts a b w
  obtain ⟨p,r,g,e⟩ := s.shifts a b (w.1,0)
  simp only [Prod.mk_add_mk,add_zero] at p r
  simp only [GaugePair.setup,pair,flatSetup,pencilField,anchorH,anchorV,
    i,j,l,m,i',j',l',m',Prod.fst_add,Prod.snd_add,add_zero,p,r,g,e,and_self]

theorem Comparison.periods (d : S.Comparison T q x y D A B J Q)
    (s : S.Periodic) (k : T.Periodic) (u a b : ℂ) (v : State5) :
    let f := d.pair.setup
    (f.hval u (a+2*π,b) (v+turn) = f.hval u (a,b) v ∧
      f.hval u (a,b+2*π) v = f.hval u (a,b) v) ∧
    (f.vval u (a+2*π,b) (v+turn) = f.vval u (a,b) v ∧
      f.vval u (a,b+2*π) v = f.vval u (a,b) v) ∧
    (f.twist u (a+2*π,b) (v+turn) = f.twist u (a,b) v ∧
      f.twist u (a,b+2*π) v = f.twist u (a,b) v) := by
  intro f
  have e : position (v+turn) = position v + ((2*π,0):Angles) := by simp [position,turn,Setup.momentum]
  have j : (v + turn).2.2.1 = v.2.2.1 := by simp [turn]
  have h := d.shifts s k u a b
  obtain ⟨p,r,g,l⟩ := h (position v)
  simp only [f,hval,vval,Setup.twist,e,p,r,g,l,j,true_and]
  constructor
  · rw [← fderiv_comp_add_right,funext (fun w => (h w).2.1)]
  · rw [show d.pair.setup.V u (a,b+2*π) = d.pair.setup.V u (a,b) from
      funext (fun w => (h w).2.2.2)]

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
