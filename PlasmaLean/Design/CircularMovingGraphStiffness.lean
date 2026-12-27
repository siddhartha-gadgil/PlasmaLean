/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilGrowth
public import PlasmaLean.Design.CircularMovingGraphKineticMap

/-! # Polarized energy on a linear family of ideal displacements -/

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


namespace Dilation
variable {L : ℝ}


variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (μ γ p q : ℝ)



variable (hc : ContinuousOn H K) {X : Type} [AddCommGroup X] [Module ℝ X]

theorem stiffness (pl : 0 < L) (P : X →ₗ[ℝ] motions v H N M hc)
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y))) :
    ∃ B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      ∀ x, B x x = work v H N M μ γ p q L (P x).val := by
  let Q := fun u : motions v H N M hc => action v H N M μ γ p q u.val
  have adm (u : motions v H N M hc) : Admissible v H N M u.val := u.property
  have d : Reduction.Data LinearMap.id Q :=
    ⟨fun x => ⟨x,rfl⟩, fun x => ⟨Q x,fun y e => le_of_eq (congrArg Q e.symm)⟩,
      fun a x => action_smul μ γ p q a (adm x),
      fun x y => action_parallelogram μ γ p q (adm x) (adm y) ci co,
      fun a x y => action_cross μ γ p q a (adm x) (adm y) ci co⟩
  have eq (x : motions v H N M hc) : d.form x = Q x := by
    refine le_antisymm (d.le rfl) ?_
    by_contra! bad
    obtain ⟨y,e,h⟩ := d.approx x (sub_pos.mpr bad)
    change y = x at e
    change Q y < d.form x + (Q x - d.form x) at h
    rw [e] at h
    linarith
  let F : QuadraticForm ℝ X := L • d.form.comp P
  refine ⟨QuadraticMap.associatedHom ℝ F, QuadraticMap.associated_isSymm ℝ F, ?_⟩
  intro x
  rw [QuadraticMap.associated_eq_self_apply, work_scale v H N M μ γ p q pl]
  change L * d.form (P x) = L * Q (P x)
  rw [eq]

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
