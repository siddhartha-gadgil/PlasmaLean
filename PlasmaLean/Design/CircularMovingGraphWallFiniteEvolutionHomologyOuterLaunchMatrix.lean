/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPrescribe

/-! # Matrix rates in a straight material launch -/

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


def line (L : Matrix) (t : ℝ) := ContinuousLinearMap.id ℝ Space + t • L

@[simp] theorem line_zero (L : Matrix) : line L 0 = ContinuousLinearMap.id ℝ Space := by
  ext1 z
  change z + (0:ℝ) • L z = z
  rw [zero_smul,add_zero]

@[simp] theorem line_det (L : Matrix) : (line L 0).det = 1 := by
  rw [line_zero]
  exact LinearMap.det_id

theorem line_rate (L : Matrix) : HasDerivAt (line L) L 0 := by
  simpa only [one_smul] using!
    (((hasDerivAt_id' (0:ℝ)).smul_const L).const_add (ContinuousLinearMap.id ℝ Space))

theorem line_jac (L : Matrix) : HasDerivAt (fun t => (line L t).det) (divOp L) 0 := by
  have e : (line L 0).comp (ContinuousLinearMap.id ℝ Space) = 1 := by rw [line_zero]; rfl
  have j := (ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one e).comp_hasDerivAt
    (0:ℝ) (line_rate L)
  rw [← trace_eq_div]
  simpa using! j

theorem line_inverse (L : Matrix) : HasDerivAt (fun t => (line L t).inverse) (-L) 0 := by
  have i : (line L 0).IsInvertible := by
    rw [line_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have d := ((i.contDiffAt_map_inverse (n:=1)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    0 (line_rate L)
  let A := fun t => (line L t).inverse
  have r : DifferentiableAt ℝ A 0 := d.differentiableAt
  have y := (line_rate L).clm_comp r.hasDerivAt
  have b : (fun t => (line L t).comp (A t)) =ᶠ[𝓝 (0:ℝ)]
      fun _ => ContinuousLinearMap.id ℝ Space := by
    filter_upwards [(line_jac L).continuousAt.eventually (lt_mem_nhds
      (show 0 < (line L 0).det by rw [line_det]; exact zero_lt_one))] with t ht
    have j : (line L t).IsInvertible :=
      ⟨(LinearMap.equivOfDetNeZero (line L t).toLinearMap ht.ne').toContinuousLinearEquiv,rfl⟩
    exact j.self_comp_inverse
  have l := y.unique ((hasDerivAt_const 0 (ContinuousLinearMap.id ℝ Space)).congr_of_eventuallyEq b)
  rw [show A 0 = ContinuousLinearMap.id ℝ Space by simp [A],line_zero,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] at l
  have g : deriv A 0 = -L := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  exact g ▸ r.hasDerivAt

def line_field (b : Space) (L : Matrix) (t : ℝ) := (line L t).det⁻¹ • line L t b

@[simp] theorem line_field_zero (b : Space) (L : Matrix) : line_field b L 0 = b := by
  rw [line_field,line_det,line_zero,inv_one,one_smul]
  rfl

theorem line_field_rate (b : Space) (L : Matrix) :
    HasDerivAt (line_field b L) (L b - divOp L • b) 0 := by
  have e := ((line_jac L).fun_inv (by rw [line_det]; exact one_ne_zero)).smul
    ((line_rate L).clm_apply (hasDerivAt_const 0 b))
  rw [line_det,line_zero] at e
  simpa [sub_eq_add_neg,add_comm] using! e

theorem line_test (K L : Matrix) :
    HasDerivAt (fun t => K.comp (line L t).inverse) (-(K.comp L)) 0 := by
  have d := (hasDerivAt_const (0:ℝ) K).clm_comp (line_inverse L)
  simpa using d

theorem line_trace (K L : Matrix) :
    HasDerivAt (fun t => divOp (K.comp (line L t).inverse)) (-divOp (K.comp L)) 0 := by
  simp_rw [← trace_eq_div]
  rw [← map_neg]
  exact (TauCeti.traceCLM ℝ Space).hasFDerivAt.comp_hasDerivAt 0 (line_test K L)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
