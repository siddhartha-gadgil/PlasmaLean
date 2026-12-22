/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeHolPeriod

/-! # Analytic identities for the moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}



theorem HolAt.real {a b : ℝ} (s : S.HolAt (a,b) w)
    (ha : w.1.im = 0) (hp : w.2.im = 0) :
    (S.H (a,b) w).im = 0 ∧ (S.V (a,b) w).im = 0 ∧ (S.bend (a,b) w).im = 0 := by
  have cast : (w.1,(b:ℂ)) = embedPoint (w.1.re,b) := Prod.ext (Complex.ext rfl ha) rfl
  have p : (S.P (w.1,b)).im = 0 := by rw [cast,S.lift.first,Complex.ofReal_im]
  have q : (S.Q (w.1,b)).im = 0 := by rw [cast,S.lift.second,Complex.ofReal_im]
  let v : State5 := (w.1,0,1,0,w.2 + S.P (w.1,b))
  have re : IsReal v := by simp [IsReal,v,ha,hp,p]
  have e : position v = (w.1,w.2 + S.P (w.1,b)) := by simp [position,v,Setup.momentum]
  have g : S.f.Good t (a,b) (position v) := by rw [e]; exact s.good
  have r := ComplexMetric.real S.ext g (Complex.ofReal_im t) re
  rw [ComplexMetric.curvature,e,show v.2.2.1 = 1 from rfl,one_pow,div_one] at r
  exact ⟨(Complex.add_im _ _).trans (by rw [q,r.1,zero_add]),r.2⟩

private theorem pencil_im {u a b c : ℂ} (r : ℝ)
    (hu : u.im = 0) (ha : a.im = 0) (hb : b.im = 0) (hc : c.im = 0) :
    (pencil r a b c u).im = 0 := by
  have cast {w : ℂ} (h : w.im = 0) : w = (w.re:ℂ) := Complex.ext rfl h
  rw [cast hu,cast ha,cast hb,cast hc]
  exact pencil_real _ _ _ _ _

theorem Comparison.real (d : S.Comparison T q x y D A B J Q)
    {a b : ℝ} {u : ℂ} {v : State5} (reg : RegularAt S T (a,b) v) (hu : u.im = 0)
    (hv : IsReal v) :
    (d.pair.setup.hval u (a,b) v).im = 0 ∧ (d.pair.setup.vval u (a,b) v).im = 0 ∧
    (d.pair.setup.twist u (a,b) v).im = 0 := by
  obtain ⟨_,s,k,h⟩ := reg
  have hp : (position v).2.im = 0 := by simp [position,Setup.momentum,Complex.div_im,hv.2.2.2.2,hv.2.2.1]
  obtain ⟨i,j,l⟩ := s.real hv.1 hp
  obtain ⟨i',j',l'⟩ := k.real hv.1 hp
  obtain ⟨p,r,_⟩ := h.real hv.1 (by simp)
  have a₀ : (S.anchorH (y-D) (a,b) (position v)).im = 0 := by
    simp only [anchorH,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,
      show (position v).1 = v.1 from rfl,i,hp,p,r]
    ring
  have b₀ : (S.anchorV (y-D) (a,b) (position v)).im = 0 := by
    simp [anchorV,show (position v).1 = v.1 from rfl,j,r]
  refine ⟨pencil_im ((x-y)/D) hu i i' a₀,pencil_im ((x-y)/D) hu j j' b₀,?_⟩
  rw [d.twist_eq _ s k h]
  have e := pencil_im ((x-y)/D) hu l l' l
  have g : (v.2.2.1^2).im = 0 := by simp [sq,Complex.mul_im,hv.2.2.1]
  simp only [Complex.div_im,e,g,zero_mul,mul_zero,sub_self]

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
