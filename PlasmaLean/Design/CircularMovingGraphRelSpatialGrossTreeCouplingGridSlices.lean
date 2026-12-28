/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGrid

/-! # Exact snapshot and occupation marginals on one kinetic history -/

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

/-- Observing the last coordinate of a prefix gives the current phase slice. -/
theorem now_map (H : Measure (ℕ → State)) (n : ℕ) :
    (H.map (past n)).map (now n) = H.map (fun w => w n) := by
  rw [Measure.map_map (now_meas n) (past_meas n)]
  rfl

/-- The second coordinate of a joined law is obtained by applying the
current-state kernel at the current marginal. -/
theorem joined_second (H : Measure (ℕ → State)) [IsFiniteMeasure H]
    (K : ℕ → Kernel State State) (n : ℕ) [IsFiniteKernel (K n)] :
    (joined H K n).map Prod.snd = K n ∘ₘ H.map (fun w => w n) := by
  rw [joined,← Measure.snd,Measure.snd_compProd,← now_map H n,
    Measure.bind_map (now_meas n).aemeasurable (K n).aemeasurable]
  rfl

/-- The finite history followed by the next endpoint is a Borel observation. -/
theorem past_next_meas (n : ℕ) :
    Measurable (fun w : ℕ → State => (past n w,w (n+1))) :=
  (past_meas n).prodMk (measurable_pi_apply _)

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- Every deterministic observation has the actual measured snapshot
augmented only by the frozen phase states. -/
theorem marginal (n : ℕ) : H.map (fun w => w n) = snapshot D y i (τ n) := by
  have := p.finite
  induction n with
  | zero => exact p.initial
  | succ n h =>
    have := (p.step n).endpoint
    have e := joined_second H K n
    rw [p.joint,Measure.map_map measurable_snd (past_next_meas n),h,(p.step n).last] at e
    exact e

/-- Keeping states at their own observation clock discards every frozen
state and recovers the measured thermal phase-space distribution. -/
theorem active (n : ℕ) :
    (H.map (fun w => w n)).restrict {z | z.1 = τ n} = sample D y i (τ n) := by
  rw [p.marginal n,snapshot_active (p.step n).regular]

/-- The history-indexed occupation recovers the entire measured phase
occupation on the next slab. -/
theorem occupied_map (n : ℕ) :
    (joined H L n).map Prod.snd = occupied D y i (τ n) (τ (n+1)) := by
  have := p.finite
  have := (p.step n).occupation
  rw [joined_second,p.marginal n,(p.step n).visits]

/-- Pullback of an almost-everywhere statement to histories. -/
theorem past_ae {A : State → Prop} (h : ∀ᵐ x ∂snapshot D y i (τ n), A x) :
    ∀ᵐ v ∂H.map (past n), A (now n v) := by
  rw [← p.marginal n,← now_map H n] at h
  exact ae_of_ae_map (now_meas n).aemeasurable h

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
