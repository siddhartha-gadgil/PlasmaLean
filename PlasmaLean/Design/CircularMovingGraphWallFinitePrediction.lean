/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteBudget

/-! # Controlling the actual field by its first-order reference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D W : Set Space}
    {Φ : Space ≃ₜ Space} {p γ h K : ℝ}

/-- Compare the measured field on the moving volume to the reference
field extrapolated there by its first derivative, separately per side.
This only uses the original one-sided derivative. -/
def prediction (Φ : Space ≃ₜ Space) (V B : Space → Space) (y : Space) :=
  B (Φ.symm y) + fderiv ℝ B (Φ.symm y) (V (Φ.symm y))

theorem prediction_diff (w : Chart W V Φ) (dv : DifferentiableAt ℝ V x)
    (db : DifferentiableAt ℝ B x) (div : fieldDiv B x = 0) (U : Space → Space) :
    pathJac V 1 x • (pushField Φ (B+U) (Φ x) - prediction Φ V B (Φ x)) =
      response V B U x + fderiv ℝ V x (U x) -
        (pathJac V 1 x-1-fieldDiv V x) • B x -
        (pathJac V 1 x-1) • fderiv ℝ B x (V x) := by
  have l := push_law (B+U) (D:=univ)
    (fun y _ => homeo_nz Φ (w.smooth.of_le (by norm_num)) (w.backward.of_le (by norm_num)) y)
    x (mem_univ x)
  rw [w.jac,abs_of_pos (w.pos x),w.apply_deriv] at l
  have e : frozen V B x = transport V B x - fderiv ℝ B x (V x) :=
    eq_sub_of_add_eq (transport_eq dv db div).symm
  rw [smul_sub,l,prediction,Φ.symm_apply_apply,Pi.add_apply,map_add,response,
    Pi.add_apply,e,transport,smul_add,sub_smul,sub_smul,sub_smul,one_smul,one_smul]
  abel

theorem Bounds.small_det (b : Bounds V B p h K x) (ph : 0 ≤ h)
    (tiny : 2*(2+K)*h ≤ 1/4) :
    1/2 ≤ pathJac V 1 x ∧ pathJac V 1 x ≤ 2 := by
  obtain ⟨e,g⟩ := abs_le.mp b.jac
  constructor <;> linarith

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
