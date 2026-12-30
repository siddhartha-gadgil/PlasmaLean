/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidTarget

/-! # Derivatives of a localized height -/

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

def normal (m : Mask k) := gradient (m.localize k.h)
def vector (m : Mask k) (ℓ : ℝ) (x : Space) := ℓ⁻¹ • normal m (ℓ⁻¹ • x)

theorem normal_smooth (m : Mask k) (c : Smooth k) : ContDiff ℝ ∞ (normal m) :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp
    ((m.regular c.level).fderiv_right (by simp))

theorem vector_smooth (m : Mask k) (c : Smooth k) (ℓ : ℝ) : ContDiff ℝ ∞ (vector m ℓ) :=
  ((normal_smooth m c).comp (contDiff_id.const_smul (ℓ⁻¹))).const_smul _

theorem gradient_pair (m : Mask k) (c : Smooth k) (ℓ : ℝ) (x v : Space) :
    fderiv ℝ (height m ℓ) x v = ⟪v,vector m ℓ x⟫ := by
  let g := fun y : Space => ℓ⁻¹ • y
  have p : HasFDerivAt g (ℓ⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have h := ((m.regular c.level).differentiable (by simp) (g x)).hasFDerivAt.comp x p
  change fderiv ℝ (m.localize k.h ∘ g) x v = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (m.localize k.h) (ℓ⁻¹ • x) (ℓ⁻¹ • v) = _
  rw [map_smul,vector,real_inner_smul_right,
    real_inner_comm _ v,normal,gradient,← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem vector_deriv (m : Mask k) (c : Smooth k) (ℓ : ℝ) (x v : Space) :
    fderiv ℝ (vector m ℓ) x v = ℓ⁻¹ • fderiv ℝ (normal m) (ℓ⁻¹ • x) (ℓ⁻¹ • v) := by
  let g := fun y : Space => ℓ⁻¹ • y
  have p : HasFDerivAt g (ℓ⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul ℓ⁻¹
  have h := ((normal_smooth m c).differentiable (by simp) (g x)).hasFDerivAt.comp x p
  exact congrArg (fun f : Space →L[ℝ] Space => f v) (h.const_smul ℓ⁻¹).fderiv

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
