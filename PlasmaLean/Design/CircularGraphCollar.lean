/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPullForm
public import PlasmaLean.Design.CircularGraphPeriod

/-! # A convex collar about the invariant graph in the lifted coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

def graphCollar : Set Plane := univ ×ˢ Ioo (5/4:ℝ) (19/4)

theorem collar_convex : Convex ℝ graphCollar := convex_univ.prod (convex_Ioo _ _)

theorem collar_open : IsOpen graphCollar := isOpen_univ.prod isOpen_Ioo

theorem collar_sub : graphCollar ⊆ actionStrip := by
  intro x hx
  exact ⟨trivial,lt_trans (by norm_num) hx.2.1,lt_trans hx.2.2 (by norm_num)⟩

variable {τ s r : ℝ} {E : Plane → Plane}

theorem InvariantGraph.mem_collar (g : InvariantGraph τ s r E)
    (hf : GoodFrequency τ s r) (t : ℝ) : g.X t ∈ graphCollar :=
  ⟨trivial,lt_of_lt_of_le (by norm_num) (g.action hf t).1,
    lt_of_le_of_lt (g.action hf t).2 (by norm_num)⟩

theorem CircleInput.collar (h : CircleInput τ s r E) (small : s^2 * |τ| < 1/4) :
    MapsTo (twistStep τ s E) graphCollar actionStrip := by
  intro x hx
  have b := (h.2.2.2.1.global x (Ioo_subset_Icc_self (collar_sub hx).2)).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Prod.norm_def] at b
  have e := (max_lt_iff.mp b).2
  rw [Real.norm_eq_abs] at e
  have d : |s^2 * (E x).2| < 1/4 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_mul_of_nonneg_left e.le (sq_nonneg s)).trans_lt small
  refine ⟨trivial,?_⟩
  change x.2 + s^2 * (E x).2 ∈ Ioo (1:ℝ) 5
  constructor <;> linarith [hx.2.1,hx.2.2,(abs_lt.mp d).1,(abs_lt.mp d).2]

theorem CircleInput.shift_period (h : CircleInput τ s r E) (x : Plane) :
    twistStep τ s E (x + ((2*π,0) : Plane)) = twistStep τ s E x + ((2*π,0) : Plane) := by
  rw [show x + ((2*π,0) : Plane) = (x.1+2*π,x.2) by ext <;> simp]
  ext <;> simp [twistStep,h.2.2.2.1.1 x]
  ring

end PlasmaLean.Circular.Construction.Flow
