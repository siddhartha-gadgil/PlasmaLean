/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalClockChange

/-! # Conversion and kinetic martingale laws on the laboratory clock -/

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

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

def law (κ : ℝ) (Q : Measure Run) := population κ (Q.map project)

def conversionValue (κ : ℝ) (a : State → ℝ) (z : Book) (t : ℝ) :=
  (if endTime κ z < t then (1 : ℝ) else 0) - exposure κ (hazard κ a) z t

def kineticValue (κ : ℝ) (f g : State → ℝ) (z : Book) (t : ℝ) :=
  f (phaseAt κ z t) - exposure κ g z t

def Solves (p : 0 < κ) (μ : Measure Book) (f g : State → ℝ) : Prop :=
  ∃ Y : Duration κ → Book → ℝ, Martingale Y (view p) μ ∧
    ∀ᵐ z ∂μ, Continuous (fun u => Y u z) ∧
      ∀ u : Duration κ, Y u z = kineticValue κ f g z u.val

theorem conversion (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    ∃ Y : Duration κ → Book → ℝ, Martingale Y (view p) (law κ Q) ∧
      ∀ᵐ z ∂law κ Q, ∀ u : Duration κ, Y u z = conversionValue κ a z u.val := by
  have := q.joined.finite
  refine ⟨_,time_change p q.conversion_readout,?_⟩
  filter_upwards [population_ae κ q.projected] with z v u
  obtain ⟨h,rfl,b⟩ := v
  have e : finish h < (instantAt p u).val ↔ endTime κ (project h) < u.val := by
    rw [instantAt,endTime,b.project_last]
    exact lt_div_iff₀' p
  have i : ∀ x, hazard κ a (expand κ x) = a x/κ := by
    intro x
    rw [hazard,contract_expand p]
  simp only [Function.comp_apply,conversionReadout,Pi.sub_apply,b.countReadout_eq,
    b.observedDebit_eq,conversionValue,projected_exposure b p a _ i,countBefore,
    indicator,mem_ofPred_eq,e,Pi.one_apply]
  rfl

theorem pullback (q : Complete D y i a J F U r Q) (p : 0 < κ)
    (d : Regular D) (m : u₁ ∈ tests y i) {f g : State → ℝ}
    (v : ∀ x, f (expand κ x) = u₁.1 x)
    (l : ∀ x, g (expand κ x) = u₁.2.1 x/κ) :
    Solves p (law κ Q) f g := by
  have := q.joined.finite
  refine ⟨_,time_change p (q.motion_readout d m),?_⟩
  filter_upwards [population_ae κ (q.projected.and (q.project_continuous d m))] with z w
  obtain ⟨⟨h,rfl,b⟩,c⟩ := w
  have k : Continuous (instantAt p) :=
    (continuous_subtypeVal.div_const κ).subtype_mk (fun u => Dilute.clock_time p u.property)
  refine ⟨c.comp k,?_⟩
  intro u
  rw [Function.comp_apply,b.motionReadout_eq,kineticProcess,correctedPhase,kineticValue,
    projected_phase b p u.property,v,projected_exposure b p _ _ l]
  rfl

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
