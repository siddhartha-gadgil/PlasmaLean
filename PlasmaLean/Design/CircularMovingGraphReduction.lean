/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilResponse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Infimum of a quadratic energy on fibers of a linear map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank

namespace Reduction

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {T : X →ₗ[ℝ] Y} {Q : X → ℝ}

def lower (T : X →ₗ[ℝ] Y) (Q : X → ℝ) (y : Y) :=
  sInf {a : ℝ | ∃ x, T x = y ∧ Q x = a}

structure Data (T : X →ₗ[ℝ] Y) (Q : X → ℝ) : Prop where
  onto : Function.Surjective T
  bound : ∀ y, ∃ b : ℝ, ∀ x, T x = y → b ≤ Q x
  scale : ∀ a : ℝ, ∀ x, Q (a • x) = a^2 * Q x
  para : ∀ x y, Q (x+y) + Q (x-y) = 2*(Q x + Q y)
  cross : ∀ a : ℝ, ∀ x y, Q (a • x+y) = a^2*Q x + Q y + a*(Q (x+y)-Q x-Q y)

namespace Data

variable (d : Data T Q)
include d

theorem le {x : X} {y : Y} (e : T x = y) : lower T Q y ≤ Q x := by
  obtain ⟨b,bd⟩ := d.bound y
  exact csInf_le ⟨b,by rintro _ ⟨z,h,rfl⟩; exact bd z h⟩ ⟨x,e,rfl⟩

theorem approx (y : Y) {ε : ℝ} (p : 0 < ε) :
    ∃ x, T x = y ∧ Q x < lower T Q y + ε := by
  obtain ⟨x,e⟩ := d.onto y
  obtain ⟨_,⟨z,h,rfl⟩,l⟩ := exists_lt_of_csInf_lt
    (s := {a : ℝ | ∃ x, T x = y ∧ Q x = a}) ⟨Q x,x,e,rfl⟩
    (show lower T Q y < lower T Q y + ε from lt_add_of_pos_right _ p)
  exact ⟨z,h,l⟩

theorem sequence (y : Y) :
    ∃ f : ℝ → X, (∀ t : ℝ, T (f t) = y) ∧ Tendsto (fun t => Q (f t)) (𝓝[>] 0) (𝓝 (lower T Q y)) := by
  have ex (t : ℝ) : ∃ x, T x = y ∧ (0 < t → Q x < lower T Q y + t) := by
    by_cases p : 0 < t
    · obtain ⟨x,e,b⟩ := d.approx y p
      exact ⟨x,e,fun _ => b⟩
    obtain ⟨x,e⟩ := d.onto y
    exact ⟨x,e,fun h => (p h).elim⟩
  choose f e b using ex
  have lim : Tendsto (fun t : ℝ => lower T Q y + t) (𝓝[>] 0) (𝓝 (lower T Q y)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.const_add (lower T Q y)
  refine ⟨f,e,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun t => d.le (e t)) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (b t ht).le

theorem lower_scale (a : ℝ) (y : Y) : lower T Q (a • y) = a^2 * lower T Q y := by
  have aux (b : ℝ) (z : Y) : lower T Q (b • z) ≤ b^2 * lower T Q z := by
    obtain ⟨f,e,c⟩ := d.sequence z
    apply ge_of_tendsto (c.const_mul (b^2))
    exact Eventually.of_forall fun t => (d.le (show T (b • f t) = b • z by rw [map_smul,e])).trans
      (d.scale b (f t)).le
  refine le_antisymm (aux a y) ?_
  by_cases ha : a = 0
  · subst a
    have e := aux 2 (0:Y)
    simp only [smul_zero] at e
    rw [zero_smul,zero_pow (by norm_num : 2 ≠ 0),zero_mul]
    linarith
  have e := aux a⁻¹ (a • y)
  rw [inv_smul_smul₀ ha,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)] at e
  rwa [mul_comm]

theorem lower_para (x y : Y) :
    lower T Q (x+y) + lower T Q (x-y) = 2*(lower T Q x + lower T Q y) := by
  have aux (u v : Y) :
      lower T Q (u+v) + lower T Q (u-v) ≤ 2*(lower T Q u + lower T Q v) := by
    obtain ⟨f,e,a⟩ := d.sequence u
    obtain ⟨g,h,b⟩ := d.sequence v
    apply ge_of_tendsto ((a.add b).const_mul 2)
    apply Eventually.of_forall
    intro t
    rw [← d.para]
    exact add_le_add (d.le (by rw [map_add,e,h])) (d.le (by rw [map_sub,e,h]))
  apply le_antisymm (aux x y)
  have e := aux (x+y) (x-y)
  rw [show x+y+(x-y) = (2:ℝ) • x by rw [two_smul]; abel,
    show x+y-(x-y) = (2:ℝ) • y by rw [two_smul]; abel,d.lower_scale,d.lower_scale] at e
  linarith

theorem sum_limit {x y : Y} {f g : ℝ → X}
    (e : ∀ t, T (f t) = x) (h : ∀ t, T (g t) = y)
    (a : Tendsto (fun t => Q (f t)) (𝓝[>] 0) (𝓝 (lower T Q x)))
    (b : Tendsto (fun t => Q (g t)) (𝓝[>] 0) (𝓝 (lower T Q y))) :
    Tendsto (fun t => Q (f t + g t)) (𝓝[>] 0) (𝓝 (lower T Q (x+y))) := by
  have c := ((a.add b).const_mul 2).sub_const (lower T Q (x-y))
  rw [← d.lower_para,add_sub_cancel_right] at c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c
    (fun t => d.le (by rw [map_add,e,h])) ?_
  intro t
  have l := d.le (show T (f t-g t) = x-y by rw [map_sub,e,h])
  dsimp
  linarith only [l,d.para (f t) (g t)]

open QuadraticMap

theorem lower_cross (r : ℝ) (x y : Y) :
    lower T Q (r • x+y) = r^2*lower T Q x + lower T Q y +
      r*(lower T Q (x+y)-lower T Q x-lower T Q y) := by
  obtain ⟨f,e,a⟩ := d.sequence x
  obtain ⟨g,h,b⟩ := d.sequence y
  have c := d.sum_limit e h a b
  have s := d.sum_limit (f := fun t => r • f t) (x := r • x)
    (by intro t; rw [map_smul,e]) h (by
      rw [d.lower_scale]
      simp_rw [d.scale]
      exact a.const_mul _) b
  simp_rw [d.cross] at s
  exact tendsto_nhds_unique s (((a.const_mul (r^2)).add b).add (((c.sub a).sub b).const_mul r))

theorem polar_scale (r : ℝ) (x y : Y) :
    polar (lower T Q) (r • x) y = r • polar (lower T Q) x y := by
  unfold polar
  rw [d.lower_cross,d.lower_scale,smul_eq_mul]
  ring

theorem polar_sum (x z y : Y) :
    polar (lower T Q) (x+z) y = polar (lower T Q) x y + polar (lower T Q) z y := by
  have aux (u v : Y) : polar (lower T Q) (u+v) y + polar (lower T Q) (u-v) y =
      2*polar (lower T Q) u y := by
    unfold polar
    rw [show u+v+y = u+y+v by abel, show u-v+y = u+y-v by abel]
    linarith only [d.lower_para (u+y) v,d.lower_para u v]
  have h := aux z x
  rw [add_comm z x,show z-x = (-1:ℝ) • (x-z) by rw [neg_one_smul]; abel,
    d.polar_scale,smul_eq_mul] at h
  linarith only [h,aux x z]

def form (d : Data T Q) : QuadraticForm ℝ Y :=
  QuadraticMap.ofPolar (lower T Q)
    (fun a x => by rw [d.lower_scale,pow_two,smul_eq_mul]) d.polar_sum d.polar_scale

theorem nonneg_iff : (∀ y, 0 ≤ d.form y) ↔ ∀ x, 0 ≤ Q x := by
  refine ⟨fun h x => le_trans (h (T x)) (d.le rfl), fun h y => ?_⟩
  obtain ⟨f,_,a⟩ := d.sequence y
  change 0 ≤ lower T Q y
  exact ge_of_tendsto a (Eventually.of_forall fun t => h (f t))

end Data
end Reduction
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
