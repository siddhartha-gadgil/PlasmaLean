/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPrior

/-! # Excursion risk and nonanticipating observations of a recorded visit -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

/-- A test of a prefix and current path. It can depend on all earlier
records. If the present clock has not yet rung, the actual value of
that clock beyond the observation time cannot influence the test. -/
structure Observed (s : ℝ) (E : Set Visit) : Prop where
  meas : MeasurableSet E
  causal : ∀ b : Archive, ∀ z : Enlarged, ∀ t v : ℝ, s ≤ t → s ≤ v →
    ((b,z,t) ∈ E ↔ (b,z,v) ∈ E)

def risk (a : State → ℝ) (s v : ℝ) (x : Arc) :=
  ∫⁻ u in Ico s v, atRisk a x u ∂labTime

theorem atRisk_meas (m : Measurable a) : Measurable (Function.uncurry (atRisk a)) := by
  let f := (fun z : Arc × ℝ => ENNReal.ofReal (a (state (readTime z))))
  have l : Measurable f := ((m.comp state_meas).comp readTime_meas).ennreal_ofReal
  have e : Function.uncurry (atRisk a) = onArc.indicator f := by
    ext1 z
    by_cases h : z.1 ∈ running z.2 <;> simp [Function.uncurry,atRisk,onArc,f,readTime,h]
  rw [e]
  exact l.indicator onArc_meas

theorem risk_meas (m : Measurable a) (s v : ℝ) : Measurable (risk a s v) :=
  (atRisk_meas m).lintegral_prod_right

theorem paired_integral [SFinite μ] (r : Arc) (G : Kernel State Run) [IsMarkovKernel G]
    (e : MeasurableSet E) {g : Arc → ℝ≥0∞} (m : Measurable g) :
    (∫⁻ z in E, g z.2 ∂paired r G μ) = ∫⁻ x, g x * chance r G E x ∂μ := by
  have k : Measurable (fun z : Visit => g z.2) := m.comp measurable_snd
  rw [← lintegral_indicator e,paired,lintegral_map (k.indicator e) (filing_meas r),
    Measure.lintegral_compProd (f:=fun a => E.indicator (fun z => g z.2) (filing r a))
      ((k.indicator e).comp (filing_meas r))]
  apply lintegral_congr
  intro x
  let S := (fun h => filing r (x,h)) ⁻¹' E
  have j : MeasurableSet S := ((filing_meas r).comp measurable_prodMk_left) e
  change _ = g x * G (start x) S
  rw [← setLIntegral_const,← lintegral_indicator j]
  apply lintegral_congr
  intro z
  by_cases i : filing r (x,z) ∈ E
  · rw [indicator_of_mem i,indicator_of_mem (show z ∈ S from i)]
    rfl
  rw [indicator_of_notMem i,indicator_of_notMem (show z ∉ S from i)]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
