/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOperator

/-! # Vacuum metric under an arbitrary regular material path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


def gram (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) : Matrix :=
  (Material.J R t x)⁻¹ • (Material.F R t x).adjoint.comp (Material.F R t x)

theorem gram_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x a b : Space) :
    ⟪gram R t x a,b⟫ = Gap.form R t x a b := by
  change ⟪(Material.J R t x)⁻¹ • (Material.F R t x).adjoint (Material.F R t x a),b⟫ = _
  rw [real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,Gap.form,div_eq_inv_mul]

variable (c : Regular R) (z : R 0 = Homeomorph.refl _)

include z in
theorem gram_zero (x : Space) : gram R 0 x = ContinuousLinearMap.id ℝ Space := by
  rw [gram,first_J z,first_F z,inv_one,ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp]
  exact one_smul ℝ _

include c z

theorem gram_smooth (x : Space) : ContDiffAt ℝ 1 (Function.uncurry (gram R)) (0,x) := by
  have h : Function.uncurry (Material.J R) (0,x) ≠ 0 :=
    (first_J z x).trans_ne one_ne_zero
  have a := (smooth_F c).contDiffAt (x:=(0,x))
  exact ((smooth_J c).contDiffAt.inv h).smul ((adjoint_smooth.contDiffAt.comp _ a).clm_comp a)

theorem gram_rate (x : Space) : HasDerivAt (fun t => gram R t x)
    (-(firstVariation (Material.velocity R 0) x)) 0 := by
  let adj : Matrix →L[ℝ] Matrix :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have h := rate_F c 0 x
  have d : HasDerivAt (fun t => (Material.F R t x).adjoint) (Material.Fdot R 0 x).adjoint 0 :=
    adj.hasFDerivAt.comp_hasDerivAt 0 h
  have j := ((rate_J c 0 x).fun_inv (by rw [first_J z]; exact one_ne_zero)).smul (d.clm_comp h)
  convert j using 1
  · rfl
  rw [initial_Jdot c z,first_J z,first_F z,Fdot_eq c,ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,firstVariation,one_pow,
    div_one,inv_one]
  ext1 w
  let L := fderiv ℝ (Material.velocity R 0) x
  let r := fieldDiv (Material.velocity R 0) x
  change -(r • w - L w - L.adjoint w) = (1:ℝ) • (L.adjoint w + L w) + -r • w
  rw [one_smul,neg_smul]
  abel

theorem gram_ops (k : IsCompact (closure D)) (m : MeasurableSet D) :
    ∃ (A : ℝ → Op D) (H : Op D), HasDerivAt A H 0 ∧
      A 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Acts D (gram R t) (A t)) ∧
      Acts D (fun x => -(firstVariation (Material.velocity R 0) x)) H := by
  obtain ⟨A,H,a⟩ := operator_path (gram_smooth c z) k m
  refine ⟨A,H,a.path,?_,a.local_action,?_⟩
  · ext1 v
    apply Lp.ext
    filter_upwards [a.local_action.self_of_nhds v] with x hx
    rw [hx,gram_zero z]
    rfl
  intro v
  filter_upwards [a.derivative v] with x hx
  rw [hx,(gram_rate c z x).deriv]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
