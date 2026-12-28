/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridSlices

/-! # Simultaneous almost-everywhere laws for all observations of a sequence -/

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

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- Transfer an almost-everywhere property of the measured snapshot to
the corresponding coordinate of this history. -/
theorem coordinate_ae {A : State → Prop} (h : ∀ᵐ x ∂snapshot D y i (τ n), A x) :
    ∀ᵐ w ∂H, A (w n) := by
  rw [← p.marginal n] at h
  exact ae_of_ae_map (measurable_pi_apply _).aemeasurable h

/-- One full-measure set carries all countably many conditional test
identities and every Borel time-window identity at every step. -/
theorem common {S : Set (Transition.Jet State)} (c : S.Countable) (m : ∀ u ∈ S, u ∈ tests y i) :
    ∀ᵐ w ∂H, ∀ n,
      (∀ U : Set ℝ, MeasurableSet U → L n (w n) (Prod.fst ⁻¹' U) =
        ∫⁻ z, volume (U ∩ Ioc (w n).1 z.1) ∂K n (w n)) ∧
      ∀ u ∈ S, Integrable u.1 (K n (w n)) ∧ Integrable u.2.1 (L n (w n)) ∧
        (∫ z, u.1 z ∂K n (w n)) - u.1 (w n) = ∫ z, u.2.1 z ∂L n (w n) := by
  have := c.to_subtype
  rw [ae_all_iff]
  intro n
  have e : ∀ᵐ x ∂snapshot D y i (τ n), ∀ u : S, Integrable u.val.1 (K n x) ∧
      Integrable u.val.2.1 (L n x) ∧
      (∫ z, u.val.1 z ∂K n x) - u.val.1 x = ∫ z, u.val.2.1 z ∂L n x :=
    ae_all_iff.mpr (fun u => (p.step n).dynkin _ (m _ u.property))
  filter_upwards [p.coordinate_ae (p.step n).clock,p.coordinate_ae e] with w a b
  exact ⟨a,fun u h => b ⟨u,h⟩⟩

/-- The chamber constraint holds simultaneously at every observation. -/
theorem inside : ∀ᵐ w ∂H, ∀ n, w n ∈ chamber D y i 0 10 :=
  ae_all_iff.mpr fun n => p.coordinate_ae
    (snapshot_inside (p.step n).regular y i (p.step n).start)

/-- Every adjacent pair satisfies the causal and timing constraints. -/
theorem adjacent : ∀ᵐ w ∂H, ∀ n, feasible (τ n) (τ (n+1)) (w n) (w (n+1)) := by
  have := p.finite
  rw [ae_all_iff]
  intro n
  have := (p.step n).endpoint
  have b : MeasurableSet {z : Past n × State |
      feasible (τ n) (τ (n+1)) (now n z.1) z.2} :=
    (feasible_closed _ _).measurableSet.preimage
      (((now_meas n).comp measurable_fst).prodMk measurable_snd)
  have c : ∀ᵐ z ∂joined H K n, feasible (τ n) (τ (n+1)) (now n z.1) z.2 :=
    (Measure.ae_compProd_iff b).mpr (p.past_ae (p.step n).support)
  rw [p.joint] at c
  exact ae_of_ae_map (past_next_meas n).aemeasurable c

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
