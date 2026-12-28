/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticFamily

/-! # Exact detection of the incident period by the normalized outer trace -/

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
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

/-- The periodic part of the incident potential plus the correction
potential is stationary somewhere on the outer torus. Pairing the
total trace there with the longitude tangent gives the exact incident
period per radian. No poloidal period assumption is required. -/
theorem longitude_exact {R Z : ℝ → ℝ → ℝ} {H Y : Space → Space} {Ω : Set Space}
    {f : Space → ℝ} (e : EmbeddedTorus R Z)
    (vac : VacuumField Ω H) (mem : ∀ q, torusMap R Z q ∈ Ω)
    (cf : ContDiff ℝ 1 f) (grad : ∀ q u, fderiv ℝ f (torusMap R Z q) u =
      ⟪Y (torusMap R Z q),u⟫) :
    ∃ q : AnglePoint, toroidalPeriod H R Z 0 / (2*π) =
      ⟪(H+Y) (torusMap R Z q),fderiv ℝ (torusMap R Z) q (0,1)⟫ := by
  obtain ⟨g,px,pt,dg⟩ :=
    e.toPeriodicC2Torus.exists_periodic_potential_of_curl_eq_zero vac.isOpen
      (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem 0 0
  let X := torusMap R Z
  have cx : ContDiff ℝ 2 X := e.toPeriodicC2Torus.contDiff_torusMap
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun q => (dg q).continuousAt)
  obtain ⟨q,z⟩ := periodic_critical (f:=g + f ∘ X)
    (cg.add (cf.continuous.comp cx.continuous))
    (fun q => by simp only [Pi.add_apply,Function.comp_apply,X,px,e.periodicTorus.torusMap_add_θ])
    (fun q => by simp only [Pi.add_apply,Function.comp_apply,X,pt,e.periodicTorus.torusMap_add_φ])
  refine ⟨q,?_⟩
  have d := (cf.differentiable one_ne_zero (X q)).hasFDerivAt.comp q
    (cx.differentiable (by norm_num) q).hasFDerivAt
  have k := DFunLike.congr_fun z (0,1)
  rw [((dg q).add d).fderiv,add_apply,sub_apply,sub_apply,
    ContinuousLinearMap.comp_apply,grad,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    zero_apply] at k
  change torusForm H R Z q (0,1) - _ * (0:ℝ) - _ * (1:ℝ) + _ = 0 at k
  rw [Pi.add_apply,inner_add_left]
  change _ = torusForm H R Z q (0,1) + _
  linarith only [k]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
