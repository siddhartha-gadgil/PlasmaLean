/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistGraph
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Uniqueness of nearby lifts in the open twist strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem chart_unique (d : SectionWitness F R z ι) {x y : Plane}
    (hx : x.2 ∈ Ioo d.chart.lo d.chart.hi) (hy : y.2 ∈ Ioo d.chart.lo d.chart.hi)
    (e : d.chart.C x = d.chart.C y) (near : dist x y < 2) : x = y := by
  obtain ⟨A,B,τ,s,r,l,ha,hb,_,hs,_,_,_,lo,hi,_,coord⟩ := d.polar
  rw [lo,hi] at hx hy
  rw [coord] at e
  have px := zero_lt_one.trans hx.1
  have py := zero_lt_one.trans hy.1
  have ex := (l.rep x (Ioo_subset_Icc_self hx)).1
  have ey := (l.rep y (Ioo_subset_Icc_self hy)).1
  obtain ⟨k,hk⟩ := chart_angle_eq (e := l.e) (x := x.1) (y := y.1) ha hb hs px py ex ey e
  have ang : x.1 = y.1 := by
    by_contra ne
    have nz : k ≠ 0 := by intro h; simp [h,ne] at hk
    have one : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs nz
    have gap : 2*π ≤ dist x.1 y.1 := by
      rw [Real.dist_eq,hk,add_sub_cancel_left,zsmul_eq_mul,abs_mul,abs_of_pos two_pi_pos]
      exact le_mul_of_one_le_left two_pi_pos.le one
    rw [Prod.dist_eq] at near
    have small := (max_lt_iff.mp near).1
    linarith [Real.pi_gt_three]
  have pol := smul_right_injective Plane hs (l.e.symm.injOn ex ey e)
  unfold polarPoint at pol
  rw [ang] at pol
  have nz : ellipse A B y.1 ≠ 0 := by
    intro h
    have c : cos y.1 = 0 := (mul_eq_zero.mp (show A * cos y.1 = 0 from congrArg Prod.fst h)).resolve_left ha.ne'
    have u : sin y.1 = 0 := (mul_eq_zero.mp (show -B * sin y.1 = 0 from congrArg Prod.snd h)).resolve_left (neg_ne_zero.mpr hb.ne')
    simpa [c,u] using sin_sq_add_cos_sq y.1
  exact Prod.ext ang ((Real.sqrt_inj px.le py.le).mp (smul_left_injective ℝ nz pol))

end PlasmaLean.Circular.Construction.Flow.Persist
