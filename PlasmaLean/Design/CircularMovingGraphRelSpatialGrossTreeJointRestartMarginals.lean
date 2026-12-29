/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartLift

/-! # Physical marginals on the phase-only sample space -/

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

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

def visibleAt (t : ℝ) := {z : Book | t ∈ Icc (z first).1 (z last).1}

theorem visibleAt_meas (t : ℝ) : MeasurableSet (visibleAt t) :=
  (measurableSet_le (measurable_pi_apply _).fst measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply _).fst)

theorem Complete.project_active (q : Complete D y i a J F U r Q) (p : t ∈ I) :
    ((Q.map project).restrict (visibleAt t)).map (fun z => travel z t) =
      sample D y i t := by
  have e : project ⁻¹' visibleAt t =ᵐ[Q] inFlight t := by
    filter_upwards [q.dynamics] with h d
    change t ∈ Icc (project h first).1 (project h last).1 ↔ _
    rw [d.project_first,d.project_last]
    rfl
  have m : Measurable (fun z => travel z t) := recovered_meas.comp measurable_prodMk_right
  rw [Measure.restrict_map project_meas (visibleAt_meas t),Measure.map_map m project_meas,
    Measure.restrict_congr_set e,← q.active p]
  exact Measure.map_congr ((ae_restrict_of_ae q.dynamics).mono fun _ d => d.project_travel p)

theorem Complete.project_conversion (q : Complete D y i a J F U r Q) :
    ((Q.map project).restrict {z | (z last).1 < 10}).map (fun z => z last) =
      weight (occupied D y i 0 10) a := by
  have e : project ⁻¹' {z : Book | (z last).1 < 10} =ᵐ[Q] {h | finish h < 10} := by
    filter_upwards [q.dynamics] with h d
    change (project h last).1 < 10 ↔ _
    rw [d.project_last]
    rfl
  rw [Measure.restrict_map project_meas
    (measurableSet_lt (measurable_pi_apply _).fst measurable_const),
    Measure.map_map (measurable_pi_apply _) project_meas,
    Measure.restrict_congr_set e,← q.conversions]
  exact Measure.map_congr ((ae_restrict_of_ae q.dynamics).mono fun _ d => d.project_last)

theorem Complete.project_continuous (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) :
    ∀ᵐ z ∂Q.map project, Continuous (fun j => motionReadout u₁ j z) := by
  filter_upwards [q.lift (q.dynamics.and (q.continuous_process d l))] with z p
  obtain ⟨h,rfl,b,e⟩ := p
  simp_rw [b.motionReadout_eq]
  exact e.comp continuous_subtypeVal
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
