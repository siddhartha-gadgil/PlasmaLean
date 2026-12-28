/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRight

/-! # A real-time continuous kinetic martingale for the measured SI generator -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Every compensated observation has the conditional integral of the
terminal observation on every currently known event. -/
theorem terminal (j : u ∈ tests y i) {V : Set Book} (m : MeasurableSet[available v] V) :
    (∫ z in V, realCorrected u v z ∂P) = ∫ z in V, corrected u last z ∂P := by
  have := p.finite
  obtain ⟨a,h,k⟩ := upper_times v
  apply tendsto_nhds_unique (p.real_event_limit j k V)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  exact ((p.martingale j).setIntegral_eq (le_last (a n)) (available_le (h n) _ m)).symm

/-- A continuous-time martingale for every jet of the SI kinetic test
algebra on the same actual phase law, with exact compensation by time
integration along the continuous position and momentum process. -/
theorem real_martingale (j : u ∈ tests y i) :
    Martingale (realCorrected u) available P := by
  have := p.finite
  refine ⟨p.real_adapted j,?_⟩
  intro v w h
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (available.le v) (p.real_int j w)
    (fun _ _ _ => (p.real_int j v).integrableOn) _
    (p.real_adapted j v).aestronglyMeasurable
  intro V m _
  exact (p.terminal j m).trans (p.terminal j (available.mono h _ m)).symm

/-- The actual relativistic transport and angular scattering generator
acts along the same family of phase trajectories at every real time. -/
theorem real_tensor (j : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    Martingale (realCorrected (tensor y i α φ ψ)) available P ∧
      ∀ᵐ z ∂P, Continuous (fun v : I => realCorrected (tensor y i α φ ψ) v z) ∧
        ∀ v : I, realCorrected (tensor y i α φ ψ) v z =
          α (travel z v.val).1 * pairRead φ ψ (travel z v.val).2 -
          along (fun x => deriv α x.1 * pairRead φ ψ x.2 +
            α x.1 * generator y i φ ψ x.1 x.2) 0 v.val z := by
  have h := tensor_mem y i j f g
  exact ⟨p.real_martingale h,(p.real_value h).mono fun _ e => ⟨e.2,e.1⟩⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
