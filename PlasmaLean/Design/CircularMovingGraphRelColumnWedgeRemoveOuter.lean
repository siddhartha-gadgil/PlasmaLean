/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveData

/-! # Radial outer multipliers for compact smooth spacetime tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

structure Outer (ψ : Domain → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  radial : ∀ z : Domain, ∀ y : Space, ‖y‖ = ‖z.2.2‖ → sliceP ψ z y = ψ z

namespace Outer

variable {ψ φ : Domain → ℝ} (o : Outer ψ) {z : Domain}
include o

theorem diff (z : Domain) : DifferentiableAt ℝ ψ z :=
  o.smooth.differentiable (by simp) z

theorem bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
    |ψ z| ≤ C ∧ ‖fderiv ℝ ψ z‖ ≤ C ∧ ‖grad ψ z‖ ≤ C := by
  obtain ⟨A,a⟩ := o.compact.exists_bound_of_continuous o.smooth.continuous
  obtain ⟨B,b⟩ := (o.compact.fderiv ℝ).exists_bound_of_continuous
    (o.smooth.continuous_fderiv (by simp))
  have e : ‖embed‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖((0:ℝ),(0:Space),x)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  refine ⟨max A B,(norm_nonneg _).trans ((a 0).trans (le_max_left _ _)),fun z =>
    ⟨(a z).trans (le_max_left _ _),(b z).trans (le_max_right _ _),?_⟩⟩
  exact ((fderiv ℝ ψ z).opNorm_comp_le embed).trans
    ((mul_le_of_le_one_right (norm_nonneg _) e).trans ((b z).trans (le_max_right _ _)))

theorem lap_mul (φ : Domain → ℝ) (z : Domain) :
    AngleTest.lap (sliceP (ψ * φ) z) z.2.2 = ψ z * AngleTest.lap (sliceP φ z) z.2.2 := by
  have e (i : Fin 3) : AngleTest.curve (sliceP (ψ * φ) z) i z.2.2 =
      fun t => ψ z * AngleTest.curve (sliceP φ z) i z.2.2 t := by
    funext t
    have v : ‖AngleTest.orbit i z.2.2 t‖ = ‖z.2.2‖ := (axisRotation i t).norm_map _
    exact congrArg (fun a => a * sliceP φ z (AngleTest.orbit i z.2.2 t)) (o.radial z _ v)
  simp only [AngleTest.lap,e,deriv_const_mul_field',Finset.mul_sum]

theorem grad_mul (d : DifferentiableAt ℝ φ z) :
    grad (ψ * φ) z = ψ z • grad φ z + φ z • grad ψ z := by
  unfold grad
  rw [fderiv_mul (o.diff z) d]
  ext p
  rfl

theorem action_mul (V : Domain → Point) (ν : ℝ → ℝ) (d : DifferentiableAt ℝ φ z) :
    action V (diffusive ν) (ψ * φ) z =
      ψ z * action V (diffusive ν) φ z + φ z * fderiv ℝ ψ z (1,V z) := by
  rw [action,action,fderiv_mul (o.diff z) d,diffusive,o.lap_mul,diffusive]
  change ψ z * fderiv ℝ φ z (1,V z) + φ z * fderiv ℝ ψ z (1,V z) + _ = _
  ring

theorem action_base (V : Domain → Point) (ν : ℝ → ℝ) (z : Domain) :
    action V (diffusive ν) ψ z = fderiv ℝ ψ z (1,V z) := by
  have e (i : Fin 3) : AngleTest.curve (sliceP ψ z) i z.2.2 = fun _ => ψ z := by
    funext t
    exact o.radial z _ ((axisRotation i t).norm_map _)
  simp [action,diffusive,AngleTest.lap,e]

end Outer

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
