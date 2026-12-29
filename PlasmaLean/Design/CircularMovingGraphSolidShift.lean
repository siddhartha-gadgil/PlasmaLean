/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidEnvelope

/-! # An explicit planar homeomorphism for each short azimuthal step -/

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
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- Extend the two scalar components independently. -/
def displacement (R z : ℝ → ℝ → ℝ) (t s : ℝ) (x : ℂ) : ℂ :=
  (envelope R z Complex.re t s x : ℂ) + (envelope R z Complex.im t s x : ℂ) * Complex.I

/-- Joint continuity is retained under these extensions. -/
theorem displacement_cont (e : EmbeddedTorus R z) :
    Continuous (fun y : Plane × ℂ => displacement R z y.1.1 y.1.2 y.2) :=
  (Complex.continuous_ofReal.comp (envelope_cont e Complex.continuous_re)).add
    ((Complex.continuous_ofReal.comp (envelope_cont e Complex.continuous_im)).mul continuous_const)

/-- With this positive margin we can invert the map globally. -/
theorem perturb (e : EmbeddedTorus R z) (t s : ℝ) :
    ApproximatesLinearOn (fun x => x + displacement R z t s x)
      (ContinuousLinearMap.id ℝ ℂ) univ (1/2) := by
  intro x _ y _
  rw [ContinuousLinearMap.id_apply,show x + displacement R z t s x -
    (y + displacement R z t s y) - (x-y) =
    displacement R z t s x - displacement R z t s y by abel]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,displacement,Complex.add_re,Complex.ofReal_re,
    Complex.add_im,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  norm_num
  linarith only [envelope_bound e Complex.continuous_re t s x y,
    envelope_bound e Complex.continuous_im t s x y]

/-- The ambient meridian map, defined even when the step is large. -/
def shift (e : EmbeddedTorus R z) (t s : ℝ) : ℂ ≃ₜ ℂ :=
  (perturb e t s).toHomeomorph _ (f' := ContinuousLinearEquiv.refl ℝ ℂ) (.inr (by
    change (1/2:NNReal) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one]
    norm_num))

/-- Formula for the ambient map. -/
theorem shift_apply (e : EmbeddedTorus R z) (t s : ℝ) (x : ℂ) :
    shift e t s x = x + displacement R z t s x := rfl

/-- Prescribed displacement holds for every boundary point in a short step. -/
theorem Short.shift_eq {s : ℝ} (h : Short R z t s) (e : EmbeddedTorus R z) (a : ℝ) :
    shift e t s (sectionAt R z (a,t)) = sectionAt R z (a,t+s) := by
  rw [shift_apply,displacement,
    h.envelope_eq e (p := Complex.re) (fun x y => Complex.abs_re_le_norm (x-y)),
    h.envelope_eq e (p := Complex.im) (fun x y => Complex.abs_im_le_norm (x-y)),
    Complex.re_add_im,step,add_sub_cancel]

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
