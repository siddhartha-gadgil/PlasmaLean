/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteExpansion

/-! # Separation of the flux correction from the surface energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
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

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

/-- The linearized Eulerian magnetic change produced by the finite
deformation and the change in the pulled field. -/
def response (V B U : Space → Space) := U + frozen V B

def pairing (V B U : Space → Space) (x : Space) :=
  ⟪U x,B x⟫ + ⟪U x,_root_.gradient (fun y => ⟪B y,V y⟫) x⟫

private theorem split (U : Space → Space) (p : ℝ)
    (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x)
    (curl : fieldCurl B x = 0) (div : fieldDiv B x = 0) :
    ‖shift V B U x‖^2 + 2*⟪fderiv ℝ V x (U x),B x⟫ - total B p x * jacSecond V x =
      second V B p x - ‖frozen V B x‖^2 + ‖response V B U x‖^2 +
      2*⟪U x,_root_.gradient (fun y => ⟪B y,V y⟫) x⟫ := by
  unfold shift second response
  rw [Pi.add_apply,norm_add_sq_real,norm_add_sq_real (U x) (frozen V B x),
    transport_eq dv db div,inner_add_right,contraction_gradient db dv curl,
    inner_add_right,ContinuousLinearMap.adjoint_inner_right,real_inner_comm (B x)]
  ring

/-- A pointwise lower bound before absorbing the last error term.
The pairing and the mass correction will integrate to zero on each side. -/
theorem lower (U : Space → Space) (n : Space → ℝ) (p : ℝ) (pg : 1 < γ)
    (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x)
    (curl : fieldCurl B x = 0) (div : fieldDiv B x = 0) (j : 0 < pathJac V 1 x) :
    2*first V B p x + (second V B p x - ‖frozen V B x‖^2) +
      2*pairing V B U x + 2*p*γ/(γ-1)*(n x-1) +
      ‖response V B U x‖^2 + heat p γ (pathJac V 1 x) (n x) + error V B U p x ≤
      stored V B U n p γ x - initial B p γ x := by
  have t := shifted V B U p x j
  rw [split U p db dv curl div] at t
  dsimp only [stored,initial,pairing]
  linarith only [t,thermal_identity (n:=n x) (J:=pathJac V 1 x) pg p]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
