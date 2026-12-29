/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartMark

/-! # The exact conversion-time compensator on each auxiliary excursion -/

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


open scoped Classical

def atRisk (a : State → ℝ) (x : Arc) (t : ℝ) :=
  if x ∈ running t then ENNReal.ofReal (a (state (x.1,t))) else 0

/-- Every measurable test of the *entire uncut trajectory* can be
used to integrate the event count. The right hand side charges that
test at rate a only during the actual time at risk. -/
theorem event_integral (F : Measure Book) [IsFiniteMeasure F]
    (m : Measurable a) {g : Arc → ℝ≥0∞} (h : Measurable g) :
    (∫⁻ x, g x ∂acts F a) =
      ∫⁻ x, ∫⁻ t, atRisk a x t * g (x.1,t) ∂labTime ∂arcs F := by
  have k : Measurable (fun x => ENNReal.ofReal (a (state x))) :=
    (m.comp state_meas).ennreal_ofReal
  have e := ((k.mul h).comp readTime_meas).indicator onArc_meas
  rw [acts,lintegral_withDensity_eq_lintegral_mul _ k h,← exposure_eq,
    lintegral_map (k.mul h) readTime_meas,← lintegral_indicator onArc_meas]
  refine (lintegral_prod (μ:=arcs F) (ν:=labTime) _ e.aemeasurable).trans ?_
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro t
  by_cases r : x ∈ running t <;> simp [atRisk,r,onArc,readTime]

/-- Before the next clock rings, information may depend on the path
and on survival, never on the actual value of that future clock. -/
structure Known (s : ℝ) (E : Set Arc) : Prop where
  meas : MeasurableSet E
  causal : ∀ z : Enlarged, ∀ t v : ℝ, s ≤ t → s ≤ v → ((z,t) ∈ E ↔ (z,v) ∈ E)

def window (s v : ℝ) := {z : Arc | z.2 ∈ Ico s v}

theorem window_meas (s v : ℝ) : MeasurableSet (window s v) :=
  measurable_snd measurableSet_Ico

/-- Exact predictable increment law. The event on the left may be a
true conversion or a restart, according to the chosen channel rate. -/
theorem compensator (F : Measure Book) [IsFiniteMeasure F] (m : Measurable a)
    {s : ℝ} {E : Set Arc} (k : Known s E) (v : ℝ) :
    acts F a (E ∩ window s v) =
      ∫⁻ x in E, ∫⁻ t in Ico s v, atRisk a x t ∂labTime ∂arcs F := by
  have b := k.meas.inter (window_meas s v)
  rw [← lintegral_indicator_one b,event_integral F m (g:=(E ∩ window s v).indicator 1) (measurable_const.indicator b),
    ← lintegral_indicator k.meas]
  apply lintegral_congr
  intro x
  by_cases j : x ∈ E
  · rw [indicator_of_mem j,← lintegral_indicator measurableSet_Ico]
    apply lintegral_congr
    intro t
    by_cases r : t ∈ Ico s v
    · rw [indicator_of_mem r]
      by_cases e : x ∈ running t
      · have l : (x.1,t) ∈ E := (k.causal x.1 t x.2 r.1 (r.1.trans e.2)).mpr j
        rw [indicator_of_mem (show (x.1,t) ∈ E ∩ window s v from ⟨l,r⟩),Pi.one_apply,mul_one]
      simp [atRisk,e]
    rw [indicator_of_notMem r,indicator_of_notMem
      (show (x.1,t) ∉ E ∩ window s v from fun l => r l.2),mul_zero]
  rw [indicator_of_notMem j,← lintegral_zero (μ:=labTime)]
  apply lintegral_congr
  intro t
  by_cases r : (x.1,t) ∈ E ∩ window s v
  · have l : s ≤ t := r.2.1
    have e : x ∉ running t := fun h =>
      j ((k.causal x.1 t x.2 l (l.trans h.2)).mp r.1)
    simp [atRisk,e]
  rw [indicator_of_notMem r,mul_zero]

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
