/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMix
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentDerivative

/-! # A compact unit-mass probe for the fourfold spatial average -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Pulse.Retarded (smooth_mix compact_mix)

structure Bump (g : Space → ℝ) (r : ℝ) : Prop where
  regular : ContDiff ℝ 1 g
  compact : HasCompactSupport g
  pos : ∀ x, 0 ≤ g x
  mass : ∫ x, g x = 1
  support : ∀ x, g x ≠ 0 → ‖x‖ ≤ r

variable {g : Space → ℝ} {r h : ℝ} {k : MaxwellGroup.Kernel}

theorem Bump.mix (d : Bump g r) (p : k.UnitAt h) :
    Bump (Pulse.Retarded.mix k g) (r+h) := by
  refine ⟨smooth_mix k d.regular d.compact,compact_mix k d.compact,fun x =>
    integral_nonneg fun y => mul_nonneg (p.pos y) (d.pos _),?_,?_⟩
  · unfold Pulse.Retarded.mix
    rw [integral_convolution _ (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)
      (d.regular.continuous.integrable_of_hasCompactSupport d.compact),p.mass,d.mass]
    exact one_mul _
  intro x e
  by_contra! b
  apply e
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change k.f y * g (x-y) = 0
  by_cases j : g (x-y) = 0
  · rw [j,mul_zero]
  rw [p.radius y (by linarith [d.support _ j,norm_le_norm_sub_add x y]),zero_mul]

theorem four_bump (p : k.UnitAt h) : Bump (four k) (4*h) := by
  have j : Bump k.f h :=
    ⟨k.smooth.of_le (by simp),k.compact,p.pos,p.mass,
      fun x n => (lt_of_not_ge (mt (p.radius x) n)).le⟩
  rw [show 4*h = h+h+h+h by ring]
  exact ((j.mix p).mix p).mix p

theorem Bump.shift_mass (d : Bump g r) (x : ℝ) :
    (∫ y, |slideχ g x y|) = 1 := by
  simp only [slideχ,abs_of_nonneg (d.pos _)]
  rw [integral_add_right_eq_self,d.mass]

theorem Bump.shift_compact (d : Bump g r) (x : ℝ) :
    HasCompactSupport (slideχ g x) :=
  d.compact.comp_homeomorph (Homeomorph.addRight (x • axis))

theorem Bump.shift_norm (d : Bump g r) (x y : ℝ) {z : Space}
    (h : slideχ g x (z-y • axis) ≠ 0) :
    ‖z‖ ≤ r+|x|+|y| := by
  have l := d.support _ h
  have i := norm_sub_le (z-y • axis+x • axis) (x • axis)
  rw [add_sub_cancel_right,norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at i
  have j := norm_le_norm_sub_add z (y • axis)
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at j
  linarith

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
