/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialLaunchSI
public import PlasmaLean.Design.CircularMovingGraphRelOperationComplete

/-! # The canonical magnetic datum is measurable and uniformly bounded -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse Pulse.Spatial Cuts

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P₀ R N Q L ε Λ : ℝ} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {s : Sensors} {u : ℝ → Space → Cell}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

namespace LaunchCap

open PhaseData

theorem region_indicator (m : MeasurableSet A) {f : Space → Space} (h : ContinuousOn f A) :
    Measurable (A.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl m
  · convert (continuousOn_iff_continuous_domRestrict.mp h).measurable using 1
    exact funext fun x => indicator_of_mem x.property f
  · convert (measurable_const (a:= (0:Space))) using 1
    exact funext fun x => indicator_of_notMem x.property f

theorem field_measurable (v : TraceVacuum l j A₀ B₀ D₀ E₀) (mh : Measurable H) :
    Measurable (v.field H) := by
  classical
  let I := core v.R v.z
  let O := core v.S v.w
  have mi : MeasurableSet I := v.dom.oi.measurableSet
  have mo : MeasurableSet O := v.dom.oo.measurableSet
  have m₁ := region_indicator mi
    (v.coreVac.contDiffOn.continuousOn.mono (subset_closure.trans v.dom.first))
  have m₂ := region_indicator (mo.diff mi)
    (v.shellVac.contDiffOn.continuousOn.mono (fun _ h => v.dom.middle ⟨subset_closure h.1,h.2⟩))
  have m₃ := mh.add v.correction.cy.continuous.measurable
  have q : Measurable (I.piecewise (I.indicator v.F)
      (O.piecewise ((O \ I).indicator v.G) (H + v.correction.Y))) :=
    Measurable.piecewise mi m₁ (Measurable.piecewise mo m₂ m₃)
  convert q using 1
  funext z
  by_cases a : z ∈ core v.R v.z <;> by_cases b : z ∈ core v.S v.w <;>
    simp [TraceVacuum.field,I,O,a,b,indicator,piecewise]

theorem Bounds.field (h : Bounds v H C₀) (z : Space) :
    ‖v.field H z‖ ≤ ‖readB‖ * C₀ + C₀ := by
  have b := (readB.le_opNorm (magnetic ((v.field H-H) z))).trans
    (mul_le_mul_of_nonneg_left (h.step z) (norm_nonneg _))
  rw [RelBackground.read_magnetic,Pi.sub_apply] at b
  exact (norm_le_norm_sub_add (v.field H z) (H z)).trans (add_le_add b (h.incident _))

end LaunchCap

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
