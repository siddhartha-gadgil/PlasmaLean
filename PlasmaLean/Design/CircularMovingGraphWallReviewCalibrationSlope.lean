/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationOrient

/-! # Uniform second-order pressure estimate in physical normal coordinates -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

variable {F : Space → ℝ}

def productAt (Ψ : Space ≃ₜ Space) (i : CurvedFace) (F : Space → ℝ) (z : BoxPoint) :=
  signed Ψ i z * F (line Ψ i z)

theorem slope (h : RegularMove Ψ) (c : ContDiff ℝ 2 F)
    (e : ∀ p, F (movedPoint Ψ i p) = 0) (p : Plane) (r : ℝ) :
    fderiv ℝ (productAt Ψ i F) (0,p) ((r,p) - (0,p)) =
      signed Ψ i (0,p) * (r * fderiv ℝ F (movedPoint Ψ i p) (outward Ψ i p)) := by
  have d := ((signed_smooth h i).differentiable (by norm_num) (0,p)).hasFDerivAt
  have v := ((line_smooth h i).differentiable (by norm_num) (0,p)).hasFDerivAt
  have f := (c.differentiable (by norm_num) _).hasFDerivAt.comp (0,p) v
  have y := (d.mul f).fderiv
  change fderiv ℝ (signed Ψ i * (F ∘ line Ψ i)) (0,p) _ = _
  rw [y]
  simp [Function.comp_apply,zero,e,tangent h i p]

theorem radial (h : RegularMove Ψ) (c : ContDiff ℝ 2 F)
    (e : ∀ p, F (movedPoint Ψ i p) = 0) :
    ∃ d > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ angularCell, ∀ r : ℝ, |r| ≤ d →
      |areaTerm Ψ i F (r,p) - 2 * factor Ψ i F p * r| ≤ C * r^2 := by
  obtain ⟨d,pd,o⟩ := orientation h i
  have f : ContDiff ℝ 2 (productAt Ψ i F) :=
    (signed_smooth h i).mul (c.comp (line_smooth h i))
  obtain ⟨C,k,u⟩ := uniform_second
    ((isCompact_singleton (x := (0:ℝ))).prod compactCell) f
  refine ⟨min d 1,by positivity,C,k,?_⟩
  intro p hp r hr
  obtain ⟨a,b⟩ := le_min_iff.mp hr
  have z : ‖((r,p) : BoxPoint) - (0,p)‖ = |r| := by
    simp [Prod.norm_def,Real.norm_eq_abs]
  have q := u (0,p) ⟨rfl,hp⟩ (r,p) (z.le.trans b)
  rw [z,Real.norm_eq_abs,sq_abs,slope h c e] at q
  have t : productAt Ψ i F (0,p) = 0 := by simp [productAt,zero,e]
  rw [t,sub_zero] at q
  rw [areaTerm,show 2 * factor Ψ i F p * r = |signed Ψ i (0,p)| *
      (r * fderiv ℝ F (movedPoint Ψ i p) (outward Ψ i p)) by rw [factor,face h]; ring,
    same_sign (o r a p hp)]
  exact q

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
