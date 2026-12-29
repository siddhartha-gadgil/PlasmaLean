/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxAverage

/-! # Pressure surfaces of the corrected winding -/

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

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

variable {Ψ : Space ≃ₜ Space} {f : CurvedFace}

theorem area_integrable (r : RegularMove Ψ) (f : CurvedFace) :
    Integrable (movedArea Ψ f) cellMeasure := by
  have a := (r.area_smooth f).continuous
  obtain ⟨M,_,e⟩ := Sheet.cap (a.smul (r.normal_smooth f).continuous)
  apply Integrable.of_bound a.aestronglyMeasurable M
  filter_upwards [e] with q h
  change ‖movedArea Ψ f q • movedNormal Ψ f q‖ ≤ M at h
  rwa [norm_smul,r.normal_unit,mul_one] at h

theorem moved_gauss (r : RegularMove Ψ) (o : f.Outward (core f.R f.z))
    (axis : Axis.circle 0 ∈ core f.R f.z) (ci : IsCompact (closure (core f.R f.z)))
    (e : Ψ '' core f.R f.z = D) (g : Space → ℝ) (c : ContDiff ℝ 1 g) (v : Space) :
    (∫ x in D, fderiv ℝ g x v) = -(∫ q, movedArea Ψ f q *
      (⟪movedNormal Ψ f q,v⟫ * g (movedPoint Ψ f q)) ∂cellMeasure) := by
  have a (x : Space) : fieldDiv (fun y => g y • v) x = fderiv ℝ g x v := by
    rw [fieldDiv_smul (c.differentiable one_ne_zero x) (differentiableAt_const _),
      QSRank.along,fieldDiv]
    simp [divOp]
  rw [← e]
  simp_rw [← a]
  rw [r.gauss f o axis ci (A:=fun y => g y • v) (c.smul contDiff_const),movedFlux]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [r.flux_eq,real_inner_smul_left,real_inner_comm v (movedNormal Ψ f q)]
  ring

def moved (r : RegularMove Ψ) (o : f.Outward (core f.R f.z))
    (axis : Axis.circle 0 ∈ core f.R f.z) (ci : IsCompact (closure (core f.R f.z)))
    (e : Ψ '' core f.R f.z = D) (op : Cuts.Regular D)
    (j : ∀ q, movedPoint Ψ f q ∈ frontier D) : Surface D where
  regular := op
  F := movedPoint Ψ f
  n := movedNormal Ψ f
  jac := movedArea Ψ f
  cf := (r.point_smooth f).continuous
  cn := (r.normal_smooth f).continuous
  unit := r.normal_unit f
  ij := area_integrable r f
  positive := r.area_pos f
  side := fun q _ => Prompt.moved_sides r o e op.op (j q)
  gauss := moved_gauss r o axis ci e

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
