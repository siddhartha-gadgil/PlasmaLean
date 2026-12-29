/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMatrix

/-! # The linearized Piola form at the identity -/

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

variable {D E W : Set Space} {B V X Y : Space → Space} {x : Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
variable {d : ℝ × Space}


theorem line_test_field (b : Space) (L K : Matrix) :
    HasDerivAt (fun t => (K.comp (line L t).inverse) (line_field b L t))
      (-(divOp L) • K b) 0 := by
  have d := (line_test K L).clm_apply (line_field_rate b L)
  rw [line_field_zero,line_zero] at d
  have j : (ContinuousLinearMap.id ℝ Space).inverse = ContinuousLinearMap.id ℝ Space := by simp
  rw [j,ContinuousLinearMap.comp_id,map_sub,map_smul] at d
  have g : (-(K.comp L)) b + (K (L b) - divOp L • K b) = -(divOp L) • K b := by
    change -(K (L b)) + _ = _
    rw [neg_smul]
    abel
  rwa [g] at d

theorem line_pressure (b : Space) (p : ℝ) (L : Matrix) :
    HasDerivAt (fun t => ‖line_field b L t‖^2/2 + p*(line L t).det^(-(4/3:ℝ)))
      (⟪b,L b⟫ - divOp L * ‖b‖^2 - (4/3)*p*divOp L) 0 := by
  have e := ((line_field_rate b L).norm_sq.div_const (2:ℝ)).add
    (((line_jac L).rpow_const (p:=-(4/3:ℝ)) (Or.inl (by rw [line_det]; exact one_ne_zero))).const_mul p)
  rw [line_field_zero,line_det,Real.one_rpow,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at e
  convert e using 1
  ring

/-- The frozen-field part and the adiabatic part of the tangent
constitutive law, tested against an arbitrary velocity gradient. -/
theorem tangent_law (b : Space) (p : ℝ) (L K : Matrix) :
    Material.contract (stressRate b p L) K =
      ⟪L b - divOp L • b,K b⟫ +
      (divOp L * ‖b‖^2/2 - ⟪b,L b⟫ + p*divOp L/3)*divOp K +
      (‖b‖^2/2+p)*divOp (K.comp L) := by
  have j : DifferentiableAt ℝ (law b p) (line L 0) := by rw [line_zero]; exact law_diff _ _
  have f := (pairing K).hasFDerivAt.comp_hasDerivAt 0
    (j.hasFDerivAt.comp_hasDerivAt 0 (line_rate L))
  have h := (line_jac L).mul (((line_field_rate b L).inner ℝ (line_test_field b L K)).sub
    ((line_pressure b p L).mul (line_trace K L)))
  have a := f.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change Material.contract (law b p (line L t)) K = _
    rw [law,contract_piola,contract_cauchy]
    rfl))
  simp only [Pi.sub_apply,Pi.mul_apply] at a
  rw [line_field_zero,line_det,line_zero,
    show (ContinuousLinearMap.id ℝ Space).inverse = ContinuousLinearMap.id ℝ Space by simp,
    ContinuousLinearMap.comp_id,Real.one_rpow,real_inner_smul_right] at a
  rw [stressRate]
  exact a.trans (by ring)

theorem second_law (B V : Space → Space) (p : ℝ) (x : Space) :
    Material.contract (stressRate (B x) p (fderiv ℝ V x)) (fderiv ℝ V x) =
      WallPath.second V B p x + (4/3)*p*(fieldDiv V x)^2 := by
  rw [tangent_law,WallPath.second,WallPath.transport,WallPath.total,jacSecond,fieldDiv,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,real_inner_self_eq_norm_sq,inner_sub_left,
    real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_comm (fderiv ℝ V x (B x))]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
