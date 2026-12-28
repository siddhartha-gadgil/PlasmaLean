/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridCalendar

/-! # Continuous extension of the observed trajectories to all pulse times -/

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
variable {z : Book}

/-- On a uniformly continuous record the Borel reconstruction is an
ordinary limit for every instant, simultaneously. -/
theorem travel_limit (h : UniformContinuous z) (v : t ∈ I) :
    Tendsto (fun n => z (approach t n)) atTop (𝓝 (travel z t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.comp_cauchySeq (approach_cauchy v)))

/-- The extension agrees with every observed phase, even when the
time coincides with a birth or a removal. -/
theorem travel_label (h : UniformContinuous z) (a : Stamp) :
    travel z (instant a) = z a := by
  have v : instant a ∈ I := a.property
  have c : Tendsto (approach (instant a)) atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [instant_dist] using tendsto_iff_dist_tendsto_zero.mp (approach_time v)
  exact tendsto_nhds_unique (travel_limit h v) ((h.continuous.tendsto a).comp c)

/-- The recovered trajectory is uniformly continuous in real time. -/
theorem travel_uniform (h : UniformContinuous z) : UniformContinuousOn (travel z) I := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε e
  obtain ⟨δ,v,l⟩ := Metric.uniformContinuous_iff.mp h (ε/2) (half_pos e)
  refine ⟨δ,v,fun r j s k t => ?_⟩
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply le_of_tendsto ((travel_limit h j).dist (travel_limit h k))
  filter_upwards [((approach_time j).dist (approach_time k)).eventually_lt_const t] with n d
  exact (l (by rwa [instant_dist] at d)).le

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The physically represented trajectories are continuous in both
coordinates, and all sampled endpoints agree on the very same law. -/
theorem continuous_paths :
    ∀ᵐ z ∂P, ContinuousOn (travel z) I ∧ ∀ a, travel z (instant a) = z a := by
  filter_upwards [p.uniform] with z h
  exact ⟨(travel_uniform h).continuousOn,travel_label h⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
