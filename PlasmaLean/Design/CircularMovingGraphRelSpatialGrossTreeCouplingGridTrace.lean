/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridSummable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # The causal phase reconstruction on the dense observed record -/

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

/-- Reconstruct the state at time t from labels no later than t.
The total definition uses Lean's limit convention when convergence
fails. Only the proven convergence set matters for the occupation law. -/
def recovered (z : Book × ℝ) : State := limUnder atTop (fun n : ℕ => readout (2^n) z)

/-- State reconstruction is jointly Borel in the history and time. -/
theorem recovered_meas : Measurable recovered :=
  (StronglyMeasurable.limUnder (l:=atTop) (f:=fun n : ℕ => readout (2^n))
    (fun _ => (readout_meas _).stronglyMeasurable)).measurable

/-- Every recovery at or before a sampled instant depends only on that
instant's past, even when the sequence fails to converge. -/
theorem recovered_through (z : Book) (v : 0 ≤ t) (h : t ≤ instant a) :
    recovered (through a z,t) = recovered (z,t) := by
  unfold recovered
  simp only [readout_through _ z v h]

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Each scalar observable converges almost surely along the same
geometric sequence of refinements. -/
theorem scalar_recovery (j : u ∈ tests y i) :
    ∀ᵐ z ∂Q, Tendsto (fun n : ℕ => u.1 (predicted (2^n) z)) atTop (𝓝 (u.1 z.2)) := by
  obtain ⟨C,v⟩ := p.error_bound j
  have r := Transition.geometric_summable (fun _ => integral_nonneg fun _ => sq_nonneg _) v
  have k := Transition.ae_summable (fun n : ℕ => p.error_int j (2^n)) (fun _ _ => sq_nonneg _) r
  filter_upwards [k] with z h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq,abs_sub_comm] using
    h.tendsto_atTop_zero.sqrt

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
