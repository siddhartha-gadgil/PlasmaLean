/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyMeasure

/-! # The joint physical mark and all four momentum selections -/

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
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


open Dilated

/-- Spatial coordinates and reaction time use the physical clock. The
incident momenta and solid angle are unchanged. -/
def scaleMark (κ : ℝ) (m : Mark) : Mark := (κ*m.1,κ • m.2.1,m.2.2)

theorem scaleMark_meas (κ : ℝ) : Measurable (scaleMark κ) := by
  unfold scaleMark
  fun_prop

def labMark (κ : ℝ) : Chain → Mark := scaleMark κ ∘ mark

theorem labMark_meas (κ : ℝ) : Measurable (labMark κ) :=
  (scaleMark_meas κ).comp mark_meas

def sources (κ : ℝ) (ν : Measure Mark) := (κ^2).toNNReal • ν.map (scaleMark κ)

theorem labMark_law (κ : ℝ) :
    MeasurePreserving (labMark κ) (l.physical κ) (sources κ (reactions D y b P w)) := by
  refine ⟨labMark_meas κ,?_⟩
  rw [physical,Measure.map_smul _ (labMark_meas _).aemeasurable,labMark,
    ← Measure.map_map (scaleMark_meas _) mark_meas,l.mark_law.map_eq]
  rfl

/-- The same marked law yields each of the four selected momenta. -/
theorem lab_read {out : Reaction.Outcome} (o : Outlet out) (κ : ℝ) :
    (l.physical κ).map (read out ∘ labMark κ) =
      scaleCount κ ((reactions D y b P w).map (read out)) := by
  rw [← Measure.map_map (read_meas o) (labMark_meas _),(l.labMark_law κ).map_eq,sources,
    Measure.map_smul _ (read_meas o).aemeasurable,Measure.map_map (read_meas o) (scaleMark_meas _),
    scaleCount,Measure.map_map (expand_cont κ).measurable (read_meas o)]
  rfl

theorem lab_sinks (g : Operation.Cells P M L w) (h : Thermal y b P w) (κ : ℝ) :
    (l.physical κ).map (phaseD ∘ labMark κ) = scaleCount κ (removed D y 0) ∧
    (l.physical κ).map (phaseT ∘ labMark κ) = scaleCount κ (removed D y 1) := by
  have e := fuel_maps g h D
  rw [← e.1,← e.2]
  exact ⟨l.lab_read outlet_D κ,l.lab_read outlet_T κ⟩

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
