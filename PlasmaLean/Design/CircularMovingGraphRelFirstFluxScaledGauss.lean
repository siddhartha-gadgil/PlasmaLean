/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxScaledSide

/-! # Scaling the chart and its flux identity to the physical observation cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
variable {k : ℝ}

namespace Surface

variable (b : Surface D)

theorem scaled_gauss (p : 0 < k) (g : Space → ℝ) (c : ContDiff ℝ 1 g) (v : Space) :
    (∫ x in region k D, fderiv ℝ g x v) =
      -(∫ q, (k^2*b.jac q) * (⟪b.n q,v⟫ * g (k • b.F q)) ∂cellMeasure) := by
  let f : Space → ℝ := fun x => g (k • x)
  have d : ContDiff ℝ 1 f := c.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => k • x))
  have h (x : Space) : fderiv ℝ f x (k⁻¹ • v) = fderiv ℝ g (k • x) v := by
    have u : fderiv ℝ f x = _ :=
      ((c.differentiable one_ne_zero (k • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k)).fderiv
    rw [u]
    simp [inv_mul_cancel_left₀ p.ne']
  have j := Dilute.spatial p b.regular.op.measurableSet
    (fun y => fderiv ℝ f y (k⁻¹ • v))
  simp only [h,back,smul_inv_smul₀ p.ne',smul_eq_mul] at j
  rw [j,show (∫ x in D, fderiv ℝ g (k • x) v) =
    ∫ x in D, fderiv ℝ f x (k⁻¹ • v) by simp only [h],
    b.gauss f d,mul_neg,← integral_const_mul]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with q
  rw [real_inner_smul_right]
  dsimp only [f]
  field_simp

def scale (h : 0 < k) (reg : Cuts.Regular (region k D)) : Surface (region k D) where
  regular := reg
  F := fun q => k • b.F q
  n := b.n
  jac := fun q => k^2 * b.jac q
  cf := (continuous_const (y:=k)).smul b.cf
  cn := b.cn
  unit := b.unit
  ij := b.ij.const_mul (k^2)
  positive := fun q => mul_pos (pow_pos h _) (b.positive q)
  side := b.scaled_side h
  gauss := b.scaled_gauss h

theorem scale_area (h : 0 < k) (reg : Cuts.Regular (region k D)) :
    (b.scale h reg).area = k^2 * b.area :=
  integral_const_mul _ _

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
