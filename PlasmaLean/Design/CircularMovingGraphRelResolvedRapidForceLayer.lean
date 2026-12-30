/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidReady
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidMoving

/-! # Using only two derivatives of the position coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

/-- Only the defining coordinate needs two derivatives. In particular
we use no derivative of the magnetic field in this argument. -/
def C2 (k : Collar B) := ∀ x ∈ k.Ω, ContDiffAt ℝ 2 k.h x

theorem height_two (m : Mask k) (c : C2 k) : ContDiff ℝ 2 (m.localize k.h) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases a : x ∈ k.Ω
  · exact (m.smooth.of_le (by simp : 2 ≤ (∞ : WithTop ℕ∞))).contDiffAt.smul (c x a)
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [m.off x a] with z e
  rw [Mask.localize,e,zero_smul]

theorem normal_one (m : Mask k) (c : C2 k) : ContDiff ℝ 1 (normal m) :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp
    ((height_two m c).fderiv_right (by norm_num))

theorem vector_one (m : Mask k) (c : C2 k) (ℓ : ℝ) : ContDiff ℝ 1 (vector m ℓ) :=
  ((normal_one m c).comp (contDiff_id.const_smul (ℓ⁻¹))).const_smul _

theorem gradient_rule (m : Mask k) (c : C2 k) (ℓ : ℝ) (x v : Space) :
    fderiv ℝ (height m ℓ) x v = ⟪v,vector m ℓ x⟫ := by
  let g := fun y : Space => ℓ⁻¹ • y
  have p : HasFDerivAt g (ℓ⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have h := ((height_two m c).differentiable (by norm_num) (g x)).hasFDerivAt.comp x p
  change fderiv ℝ (m.localize k.h ∘ g) x v = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (m.localize k.h) (ℓ⁻¹ • x) (ℓ⁻¹ • v) = _
  rw [map_smul,vector,real_inner_smul_right,
    real_inner_comm _ v,normal,gradient,← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem vector_rule (m : Mask k) (c : C2 k) (ℓ : ℝ) (x v : Space) :
    fderiv ℝ (vector m ℓ) x v = ℓ⁻¹ • fderiv ℝ (normal m) (ℓ⁻¹ • x) (ℓ⁻¹ • v) := by
  let g := fun y : Space => ℓ⁻¹ • y
  have p : HasFDerivAt g (ℓ⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have h := ((normal_one m c).differentiable (by norm_num) (g x)).hasFDerivAt.comp x p
  exact congrArg (fun f : Space →L[ℝ] Space => f v) (h.const_smul ℓ⁻¹).fderiv

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
