/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphClassicalFields
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Continuing scalar potentials to the interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open scoped Manifold
open Metric
variable {u : Space → ℝ} {W : Space → Space}

def primitiveSegment (W : Space → Space) (p : Space × Space) :=
  ∫ t in Ioc (0:ℝ) 1, ⟪W (p.1 + t • (p.2-p.1)),p.2-p.1⟫

theorem primitiveSegment_regular (c : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (primitiveSegment W) := by
  let f := fun (p : Space × Space) (t : ℝ) => ⟪W (p.1 + t • (p.2-p.1)),p.2-p.1⟫
  have cf : ContDiff ℝ (1 : ℕ∞) (Function.uncurry f) := by
    unfold f Function.uncurry
    norm_num
    apply ContDiff.inner ℝ <;> fun_prop
  unfold primitiveSegment
  simpa only [Nat.cast_one,WithTop.coe_one] using! ContDiff.parametric_integral (μ := volume)
    isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top (a := (0:ℝ)) (b := 1)).ne cf

theorem segment_primitive (du : ∀ p ∈ U, HasFDerivAt u (innerSL ℝ (W p)) p)
    (cw : Continuous W) {x y : Space}
    (inside : ∀ t ∈ Icc (0:ℝ) 1, x + t • (y-x) ∈ U) :
    primitiveSegment W (x,y) = u y - u x := by
  let g := fun t : ℝ => x + t • (y-x)
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : g t ∈ U := by
    rw [uIcc_of_le zero_le_one] at ht
    exact inside t ht
  have d (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (u ∘ g) (inner ℝ (W (g t)) (y-x)) t := by
    have dg : HasDerivAt g (y-x) t := by
      simpa [g] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    exact (du _ (h t ht)).comp_hasDerivAt t dg
  have c : Continuous g := by unfold g; fun_prop
  have ci : ContinuousOn (fun t => inner ℝ (W (g t)) (y-x)) (uIcc (0:ℝ) 1) :=
    (cw.continuousOn.comp c.continuousOn h).inner continuousOn_const
  simpa [primitiveSegment,g,intervalIntegral.integral_of_le zero_le_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt d ci.intervalIntegrable

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
