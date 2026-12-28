/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticPeriod

/-! # A single-period primitive for the incident field plus exact correction -/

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

open Real CoilControl.SmoothBoundary Fields.QSRank ContinuousLinearMap

/-- An exact correction leaves the toroidal period unchanged. The
vanishing total meridional circulation makes this the sole period.
Only the trace of the correction needs to be a gradient. -/
theorem corrected_primitive {R Z : ℝ → ℝ → ℝ} {H Y : Space → Space} {Ω : Set Space}
    {f : Space → ℝ} (e : EmbeddedTorus R Z)
    (vac : VacuumField Ω H) (mem : ∀ q, torusMap R Z q ∈ Ω)
    (cf : ContDiff ℝ 1 f) (grad : ∀ q u, fderiv ℝ f (torusMap R Z q) u =
      ⟪Y (torusMap R Z q),u⟫)
    (z : ZeroPeriod (torusMap R Z) (H+Y)) :
    ∃ G : AnglePoint → ℝ, (∀ q, G (q + (2*π,0)) = G q) ∧
      (∀ q, G (q + (0,2*π)) = G q + toroidalPeriod H R Z 0) ∧
      ∀ q, HasFDerivAt G (torusForm (H+Y) R Z q) q := by
  let T := e.toPeriodicC2Torus
  let X := torusMap R Z
  have cx : ContDiff ℝ 2 X := T.contDiff_torusMap
  have ch (q) : ContinuousAt H (torusMap R Z q) :=
    (vac.analyticOnNhd _ (mem q)).continuousAt
  obtain ⟨g,dg⟩ := T.exists_torusPotential vac.isOpen
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem
  let G := g + f ∘ X
  have dG (q) : HasFDerivAt G (torusForm (H+Y) R Z q) q := by
    have d := (cf.differentiable one_ne_zero (X q)).hasFDerivAt.comp q
      (cx.differentiable (by norm_num) q).hasFDerivAt
    have h := (dg q).add d
    convert h using 1
    apply ContinuousLinearMap.ext
    intro u
    rw [add_apply,ContinuousLinearMap.comp_apply,grad]
    simp only [torusForm,Pi.add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      inner_add_left,X]
  have cg : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun q => (dg q).differentiableAt,by
      rw [show fderiv ℝ g = torusForm H R Z from funext fun q => (dg q).fderiv]
      exact T.continuous_torusForm ch⟩
  have cG : ContDiff ℝ 1 G := cg.add (cf.comp (cx.of_le (by norm_num)))
  have ct : Continuous (torusForm (H+Y) R Z) := by
    rw [← show fderiv ℝ G = torusForm (H+Y) R Z from funext fun q => (dG q).fderiv]
    exact cG.continuous_fderiv one_ne_zero
  have pol (φ : ℝ) : G (2*π,φ) - G (0,φ) = 0 := by
    refine Eq.trans ?_ (z φ)
    symm
    change ∫ θ in (0:ℝ)..2*π, torusForm (H+Y) R Z (θ,φ) (1,0) = _
    have ci : Continuous (fun θ => torusForm (H+Y) R Z (θ,φ) (1,0)) :=
      ((ct.comp (continuous_id.prodMk (continuous_const (y:=φ)))).clm_apply
        (continuous_const (y:=(1,0))))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun θ => G (θ,φ))
      (fun θ _ => ?_) (ci.intervalIntegrable _ _)
    exact (dG (θ,φ)).comp_hasDerivAt θ
      ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))
  refine ⟨G,?_,?_,dG⟩
  · intro q
    have a := potential_add_sub_const dG (T.torusForm_add_θ (H+Y)) q (0,q.2)
    apply sub_eq_zero.mp
    rw [a]
    simpa using pol q.2
  · rintro ⟨a,b⟩
    simp only [G,Pi.add_apply,Function.comp_apply,X,e.periodicTorus.torusMap_add_φ]
    rw [show (a,b) + (0,2*π) = (a,b+2*π) by simp,T.torusPotential_add_φ ch dg a b 0]
    ring

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
