/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTruncate

/-! # The full kinetic generator increment on a completed path -/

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

theorem Dynamics.telescope (d : Dynamics D y i h₀)
    (b : ∀ n < Join.length h₀, Frozen (Join.entry h₀ n))
    (p : PathIntegrable u₁.2.1 h₀) (j k : I) :
    jetSum u₁ j k h₀ = correctedPhase u₁ h₀ k.val - correctedPhase u₁ h₀ j.val := by
  let f := fun n => untilKnot u₁ h₀ k.val n - untilKnot u₁ h₀ j.val n
  have e (n : ℕ) (l : n < Join.length h₀) :
      stepJet u₁ j k (Join.entry h₀ n) = f (n+1) - f n := by
    have t := d.until_step l (b n l) p k.property.1
    have s := d.until_step l (b n l) p j.property.1
    unfold stepJet f
    rw [← sub_sub_sub_cancel_right _ _ (u₁.1 (start (Join.entry h₀ n))),t,s]
    abel
  rw [jetSum,Finset.sum_congr rfl (fun n h => e n (Finset.mem_range.mp h)),
    Finset.sum_range_sub]
  dsimp only [f]
  rw [d.until_start,d.until_start,d.until_end,d.until_end,sub_self,sub_zero]

theorem Complete.telescope (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) :
    ∀ᵐ h ∂Q, ∀ j k : I,
      jetSum u₁ j k h = correctedPhase u₁ h k.val - correctedPhase u₁ h j.val := by
  filter_upwards [q.dynamics,q.frozen,q.path_integrable d (regular_test d l).2.2]
    with h c b p
  exact c.telescope b p

theorem Complete.centered_phase (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) (e : j ≤ k) (b : MeasurableSet[kineticHistory r j] T) :
    Integrable (fun h => correctedPhase u₁ h k.val - correctedPhase u₁ h j.val) Q ∧
      (∫ h in T, correctedPhase u₁ h k.val - correctedPhase u₁ h j.val ∂Q) = 0 := by
  obtain ⟨m,h⟩ := q.generator_sum d l e b
  have z : jetSum u₁ j k =ᵐ[Q] (fun h =>
      correctedPhase u₁ h k.val - correctedPhase u₁ h j.val) :=
    (q.telescope d l).mono fun _ t => t j k
  exact ⟨m.congr z,(integral_congr_ae (ae_restrict_of_ae z.symm)).trans h⟩
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
