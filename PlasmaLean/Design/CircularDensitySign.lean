/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAreaDet

/-! # Normalizing a signed invariant density on the open strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

def actionStrip : Set Plane := univ ×ˢ Ioo (1:ℝ) 5

structure PreservedDensity (T : Plane → Plane) where
  ρ : Plane → ℝ
  analytic : AnalyticOnNhd ℝ ρ actionStrip
  positive : ∀ x ∈ actionStrip, 0 < ρ x
  periodic : Function.Periodic ρ ((2*π,0) : Plane)
  invariant : ∀ x ∈ actionStrip, T x ∈ actionStrip →
    ρ (T x) * (fderiv ℝ T x).det = ρ x

theorem normalize_density {T : Plane → Plane} (D : Plane → ℝ)
    (an : AnalyticOnNhd ℝ D actionStrip) (nz : ∀ x ∈ actionStrip, D x ≠ 0)
    (per : Function.Periodic D ((2*π,0) : Plane))
    (inv : ∀ x ∈ actionStrip, T x ∈ actionStrip →
      D (T x) * (fderiv ℝ T x).det = D x) : Nonempty (PreservedDensity T) := by
  have cv : Convex ℝ actionStrip := convex_univ.prod (convex_Ioo _ _)
  have cd : ContinuousOn D actionStrip := fun x hx => (an x hx).continuousAt.continuousWithinAt
  let q : Plane := (0,3)
  have mq : q ∈ actionStrip := ⟨trivial,by norm_num [q]⟩
  refine ⟨⟨fun x => D q * D x,fun x hx => analyticAt_const.mul (an x hx),?_,fun x => congrArg (D q * ·) (per x),?_⟩⟩
  · intro x hx
    rcases (nz q mq).lt_or_gt with a|a <;> rcases (nz x hx).lt_or_gt with b|b
    · exact mul_pos_of_neg_of_neg a b
    · obtain ⟨y,hy,eq⟩ := cv.isPreconnected.intermediate_value mq hx cd ⟨a.le,b.le⟩
      exact (nz y hy eq).elim
    · obtain ⟨y,hy,eq⟩ := cv.isPreconnected.intermediate_value hx mq cd ⟨b.le,a.le⟩
      exact (nz y hy eq).elim
    · exact mul_pos a b
  · intro x hx ht
    rw [mul_assoc,inv x hx ht]

end PlasmaLean.Circular.Construction.Flow
