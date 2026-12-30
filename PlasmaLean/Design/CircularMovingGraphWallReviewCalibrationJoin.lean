/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationJetGlue

/-! # Piecewise differentiability with matched tangential and normal jets -/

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

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Space → E}

theorem glue_one (c : ContDiff ℝ 1 f) (k : ContDiff ℝ 1 g)
    (a : EqOn f g (frontier U)) (b : EqOn (fderiv ℝ f) (fderiv ℝ g) (frontier U)) :
    ContDiff ℝ 1 (U.piecewise f g) ∧
      fderiv ℝ (U.piecewise f g) = U.piecewise (fderiv ℝ f) (fderiv ℝ g) := by
  have s : fderiv ℝ (f-g) = fderiv ℝ f - fderiv ℝ g :=
    funext fun x => fderiv_sub (c.differentiable one_ne_zero x) (k.differentiable one_ne_zero x)
  have j := indicator_jet (U:=U) (b:=f-g) (c.sub k) fun x hx => by
    rw [s]
    exact ⟨sub_eq_zero.mpr (a hx),sub_eq_zero.mpr (b hx)⟩
  rw [show U.piecewise f g = U.indicator (f-g) + g by
    funext x; by_cases h : x ∈ U <;> simp [indicator,piecewise,h] ]
  refine ⟨j.1.add k,?_⟩
  funext x
  rw [fderiv_add (j.1.differentiable one_ne_zero x) (k.differentiable one_ne_zero x),j.2,s]
  by_cases h : x ∈ U <;> simp [indicator,piecewise,h]

theorem glue_two (c : ContDiff ℝ 2 f) (k : ContDiff ℝ 2 g)
    (a : EqOn f g (frontier U)) (b : EqOn (fderiv ℝ f) (fderiv ℝ g) (frontier U))
    (t : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) (frontier U)) :
    ContDiff ℝ 2 (U.piecewise f g) ∧
      fderiv ℝ (U.piecewise f g) = U.piecewise (fderiv ℝ f) (fderiv ℝ g) ∧
      fderiv ℝ (fderiv ℝ (U.piecewise f g)) =
        U.piecewise (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) := by
  obtain ⟨h,l⟩ := glue_one (c.of_le (by norm_num)) (k.of_le (by norm_num)) a b
  obtain ⟨m,v⟩ := glue_one (c.fderiv_right (by norm_num)) (k.fderiv_right (by norm_num)) b t
  refine ⟨?_,l,by rw [l,v]⟩
  rw [show (2:ℕ∞ω) = 1 + 1 by norm_num,contDiff_succ_iff_fderiv,l]
  exact ⟨h.differentiable one_ne_zero,by simp,m⟩

theorem blown {g d : Space → ℝ} (a : ContDiff ℝ 3 d) (c : ContDiff ℝ 3 g)
    (z : ∀ x ∈ frontier U, d x = 0) :
    ContDiff ℝ 3 (Uᶜ.indicator (fun x => d x ^ 4 * g x)) := by
  refine indicator_power (U:=Uᶜ) (g:=g) (d:=d) 3 a ((a.pow 4).mul c) c ?_
  rw [frontier_compl]
  exact fun x hx => ⟨z x hx,Eventually.of_forall fun _ => rfl⟩

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
