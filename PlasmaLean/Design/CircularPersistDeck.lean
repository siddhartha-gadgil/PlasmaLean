/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistGlue

/-! # Deck transformations in the open twist strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem chart_deck (d : SectionWitness F R z ι) {x y : Plane}
    (hx : x ∈ strip d) (hy : y ∈ strip d)
    (e : d.chart.C x = d.chart.C y) :
    ∃ k : ℤ, x = y + k • ((2*π,0) : Plane) := by
  change x.2 ∈ Ioo d.chart.lo d.chart.hi at hx
  change y.2 ∈ Ioo d.chart.lo d.chart.hi at hy
  obtain ⟨A,B,τ,s,r,l,ha,hb,_,hs,_,_,_,lo,hi,_,coord⟩ := d.polar
  rw [lo,hi] at hx hy
  rw [coord] at e
  have px := zero_lt_one.trans hx.1
  have py := zero_lt_one.trans hy.1
  have ex := (l.rep x (Ioo_subset_Icc_self hx)).1
  have ey := (l.rep y (Ioo_subset_Icc_self hy)).1
  obtain ⟨k,hk⟩ := chart_angle_eq (e := l.e) (x := x.1) (y := y.1) ha hb hs px py ex ey e
  have per : Function.Periodic (ellipse A B) (2*π) := by
    intro t
    simp [ellipse,ellipseX,ellipseY]
  have pol := smul_right_injective Plane hs (l.e.symm.injOn ex ey e)
  unfold polarPoint at pol
  rw [hk,per.zsmul k y.1] at pol
  have nz : ellipse A B y.1 ≠ 0 := by
    intro h
    have c : cos y.1 = 0 := (mul_eq_zero.mp (show A * cos y.1 = 0 from congrArg Prod.fst h)).resolve_left ha.ne'
    have u : sin y.1 = 0 := (mul_eq_zero.mp (show -B * sin y.1 = 0 from congrArg Prod.snd h)).resolve_left (neg_ne_zero.mpr hb.ne')
    simpa [c,u] using sin_sq_add_cos_sq y.1
  have eq := (Real.sqrt_inj px.le py.le).mp (smul_left_injective ℝ nz pol)
  exact ⟨k,Prod.ext (by simpa using hk) (by simpa using eq)⟩

theorem lifted_deck (d : SectionWitness F R z ι) (P : Plane → Plane) (y : Plane) (k : ℤ) :
    lifted d P (y + k • ((2*π,0) : Plane)) = lifted d P y + k • ((2*π,0) : Plane) := by
  have per : Function.Periodic (fun z => lifted d P z - z) ((2*π,0) : Plane) := by
    intro z
    simp only [lifted_degree,add_sub_add_right_eq_sub]
  have e := per.zsmul k y
  exact sub_left_inj.mp (by rw [add_sub_add_right_eq_sub]; exact e)

end PlasmaLean.Circular.Construction.Flow.Persist
