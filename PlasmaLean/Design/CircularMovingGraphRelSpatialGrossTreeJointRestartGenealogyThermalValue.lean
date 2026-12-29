/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAshMotion

/-! # A thermal observable that vanishes when no thermal particle is present -/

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

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

variable {Y₁ : I → Book → ℝ}

variable {ψ : Space → ℝ}

/-- The thermal profile is compactly supported in momentum. -/
theorem response_integrable (b : Calibrated) (h : Continuous ψ) :
    Integrable ψ b.ash.law := by
  have m : ∀ᵐ p ∂b.ash.law, p ∈ closedBall 0 (100 + Collision.A) := by
    filter_upwards [b.ash.support] with p hp
    have l : ‖p‖ ≤ Real.sqrt (Collision.A^2 + ‖p‖^2) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    rw [mem_closedBall,dist_zero_right]
    exact l.trans (sub_le_iff_le_add.mp hp.2)
  rw [← Measure.restrict_eq_self_of_ae_mem m]
  exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- A momentum observable of the thermal descendant at the physical
time t, zero before conversion and along all surviving fast paths. -/
def measuredAsh (κ : ℝ) (ψ : Space → ℝ) (z : Chain) (t : ℝ) :=
  onAsh (fun u => if endTime κ u.2.1.1 < t then ψ (phaseAt κ u.1.1 t).2.2 else 0) z

def accumulatedAsh (κ : ℝ) (G : State → ℝ) (z : Chain) (t : ℝ) :=
  onAsh (fun u => Dilated.exposure κ G u.1.1 t) z

theorem thermal_plus_reward (p : 0 < κ) (ψ : Space → ℝ) (G : State → ℝ) :
    ∀ᵐ z ∂l.physical κ, ∀ j : Duration κ,
      thermalValue κ (Dilated.observable 1 1 ψ) G z j.val + reward ψ j z =
        measuredAsh κ ψ z j.val - accumulatedAsh κ G z j.val := by
  refine Filter.Eventually.filter_mono (l.physical_ae κ) ?_
  rw [events,ae_add_measure_iff]
  refine ⟨Timeline.left_embed.ae_map_iff.mpr ?_,Timeline.right_embed.ae_map_iff.mpr ?_⟩
  · filter_upwards with z j
    simp [thermalValue,measuredAsh,accumulatedAsh,onAsh,reward]
  filter_upwards [l.prethermal p] with z h j
  by_cases c : endTime κ z.2.1.1 < j.val
  · simp [thermalValue,onAsh,kineticValue,Dilated.observable,reward,payment,
      measuredAsh,accumulatedAsh,c,inlet,expand,after,entryState]
  obtain ⟨m,g⟩ := h _ (not_lt.mp c)
  simp [thermalValue,onAsh,kineticValue,Dilated.observable,reward,payment,
    measuredAsh,accumulatedAsh,c,m,g]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
