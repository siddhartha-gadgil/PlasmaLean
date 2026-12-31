/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Disk
public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Frequency

/-! # Physical action coordinates and the degree-one return lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ}
  {e : OpenPartialHomeomorph Plane Plane} {E : Plane → Plane}

theorem launch {z : Plane} (h : RegularLaunch F e z) : Returns F z := by
  have a := h.2.2.2.2.self_of_nhds
  exact ⟨h.inside,F.return_analytic _ h.inside,a.1,
    fun t u => a.2 t ⟨(neg_nonpos.mpr two_pi_pos.le).trans u.1,u.2⟩⟩

theorem place_eq (e : OpenPartialHomeomorph Plane Plane)
    (hb : (3-5/2)*A/omega=B) (b : 0 < B) (s : ℝ) :
    place e s = coords e A B (s/B) := by
  funext x
  rw [place,coords,SectionAudit.change hb b]

theorem Wide.unique (w : Wide F A B τ s e E)
    (a : 0 < A) (b : 0 < B) (ab : A*B = 2) (hs : s ≠ 0) {x y : Plane}
    (ix : x ∈ larger) (iy : y ∈ larger)
    (q : coords e A B s x = coords e A B s y) :
    x.2 = y.2 ∧ ∃ k : ℤ, x.1 = y.1 + k • (2*π) := by
  have mx := (w.rep x (Ioo_subset_Icc_self ix.2)).1
  have my := (w.rep y (Ioo_subset_Icc_self iy.2)).1
  have px : 0 < x.2 := lt_trans (by norm_num) ix.2.1
  have py : 0 < y.2 := lt_trans (by norm_num) iy.2.1
  have eq := smul_right_injective Plane hs (e.symm.injOn mx my q)
  exact ⟨(polar_energy a b ab x px).symm.trans ((congrArg (energy A B) eq).trans
    (polar_energy a b ab y py)), chart_angle_eq a b hs px py mx my q⟩

theorem Wide.lift (w : Wide F A B τ s e E) (x : Plane) (ix : x ∈ larger) :
    F.returnMap (coords e A B s x) = coords e A B s (twistStep τ s E x) := by
  obtain ⟨_,m,_,q⟩ := w.rep x (Ioo_subset_Icc_self ix.2)
  exact (e.left_inv m).symm.trans (congrArg e.symm q)

theorem Wide.deck (w : Wide F A B τ s e E) (x : Plane) :
    twistStep τ s E (x+(2*π,0)) = twistStep τ s E x + (2*π,0) := by
  rw [show x+((2*π,0):Plane)=(x.1+2*π,x.2) by ext <;> simp]
  simp only [twistStep,w.small.1]
  ext <;> simp
  ring

theorem Wide.branch (w : Wide F A B τ s e E) (x : Plane) (ix : x.2 ∈ Icc (1:ℝ) 5) :
    |(twistStep τ s E x).1 - x.1 - 2*π*omega| ≤ 6 * |τ| * s^2 := by
  have m := (w.small.global x (room' ix)).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Prod.norm_def,Real.norm_eq_abs] at m
  have h := (max_lt_iff.mp m).1
  have t : |τ*x.2+(E x).1| ≤ 6 * |τ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le ix.1)]
    linarith [mul_le_mul_of_nonneg_left ix.2 (abs_nonneg τ)]
  rw [show (twistStep τ s E x).1 - x.1 - 2*π*omega = (τ*x.2+(E x).1)*s^2 by
    simp only [twistStep]; ring,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_right t (sq_nonneg _)

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
