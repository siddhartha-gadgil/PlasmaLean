/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEnergy

/-! # A supporting plane with only a cubic error in the shape -/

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

/-- The tangent point in magnetic coordinates is B plus this correction. -/
def shift (V B U : Space → Space) (x : Space) := U x + transport V B x

def error (V B U : Space → Space) (p : ℝ) (x : Space) :=
  let J := pathJac V 1 x
  let S := shift V B U x
  2*⟪S,fderiv ℝ V x (U x) - (J-1-fieldDiv V x) • B x⟫ -
    (J-1)*‖S‖^2 - 2*total B p x * (fderiv ℝ V x).det

private theorem expand_aux (b a u v S : Space) (d e l J p : ℝ)
    (hs : S = u + (a-d • b)) (hj : J = 1+d+(e/2+l)) :
    2*⟪b+S,b+u+(a+v)⟫ - J*‖b+S‖^2 - ‖b‖^2 - 2*p*(J-1) =
      2*(⟪a,b⟫ - (⟪b,b⟫/2+p)*d) + 2*⟪u,b⟫ +
      (‖S‖^2 + 2*⟪v,b⟫ - (⟪b,b⟫/2+p)*e) +
      (2*⟪S,v - (J-1-d) • b⟫ - (J-1)*‖S‖^2 - 2*(⟪b,b⟫/2+p)*l) := by
  have e₁ : ⟪S,u+a⟫ = ‖S‖^2 + d*⟪S,b⟫ := by
    rw [show u+a = S+d • b by rw [hs]; abel,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [show b+u+(a+v) = b+(u+a)+v by abel,inner_add_left]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right] at e₁ ⊢
  rw [norm_add_sq_real,real_inner_comm S b,real_inner_comm a b,real_inner_comm v b,
    real_inner_comm u b,real_inner_self_eq_norm_sq,hj]
  linarith only [e₁]

theorem shifted (V B U : Space → Space) (p : ℝ) (x : Space)
    (j : 0 < pathJac V 1 x) :
    2 * first V B p x + 2*⟪U x,B x⟫ +
      (‖shift V B U x‖^2 + 2*⟪fderiv ℝ V x (U x),B x⟫ -
        total B p x * jacSecond V x) + error V B U p x ≤
      ‖B x + U x + fderiv ℝ V x (B x+U x)‖^2 / pathJac V 1 x - ‖B x‖^2 -
        2*p*(pathJac V 1 x-1) := by
  have a := tangent (B x+U x+fderiv ℝ V x (B x+U x)) (B x+shift V B U x) j
  rw [map_add] at a ⊢
  have eq := expand_aux (B x) (fderiv ℝ V x (B x)) (U x) (fderiv ℝ V x (U x))
    (shift V B U x) (fieldDiv V x) (jacSecond V x) (fderiv ℝ V x).det
    (pathJac V 1 x) p rfl (by simpa using pathJac_eq V 1 x)
  exact eq.ge.trans (sub_le_sub (sub_le_sub a le_rfl) le_rfl)

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
