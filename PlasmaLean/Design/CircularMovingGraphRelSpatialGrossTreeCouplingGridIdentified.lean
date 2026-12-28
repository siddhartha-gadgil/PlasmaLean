/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridTrace

/-! # The generator occupation is evaluation of the observed kinetic trajectory -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

omit p in
/-- Coordinatewise convergence detects convergence in the Euclidean
phase vectors. -/
theorem vector_limit {v : ℕ → Space} {x : Space}
    (h : ∀ j : Fin 3, Tendsto (fun n => v n j) atTop (𝓝 (x j))) :
    Tendsto v atTop (𝓝 x) := by
  have e : Tendsto (fun n => WithLp.ofLp (v n)) atTop (𝓝 (WithLp.ofLp x)) :=
    tendsto_pi_nhds.mpr h
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp e

/-- The same elementary time, spatial and momentum readouts determine
all coordinates of the measured kinetic state. -/
theorem state_recovery :
    ∀ᵐ z ∂Q, Tendsto (fun n : ℕ => predicted (2^n) z) atTop (𝓝 z.2) := by
  have e := p.scalar_recovery (time_mem y i (α:=id) contDiff_id)
  have c (j : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x j) :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff
  have a (j : Fin 3) : ∀ᵐ z ∂Q, Tendsto (fun n : ℕ => (predicted (2^n) z).2.1 j)
      atTop (𝓝 (z.2.2.1 j)) := by
    simpa [tensor,pairRead] using p.scalar_recovery
      (tensor_mem y i (α:=1) (ψ:=1) contDiff_const (c j) contDiff_const)
  have b (j : Fin 3) : ∀ᵐ z ∂Q, Tendsto (fun n : ℕ => (predicted (2^n) z).2.2 j)
      atTop (𝓝 (z.2.2.2 j)) := by
    simpa [tensor,pairRead] using p.scalar_recovery
      (tensor_mem y i (α:=1) (φ:=1) contDiff_const contDiff_const (c j))
  filter_upwards [e,ae_all_iff.mpr a,ae_all_iff.mpr b] with z j l k
  exact j.prodMk_nhds ((vector_limit l).prodMk_nhds (vector_limit k))

/-- No auxiliary random phase is required. Almost every joint mark is
exactly the Borel evaluation of its own recorded history at its clock. -/
theorem identified : ∀ᵐ z ∂Q, recovered (z.1,z.2.1) = z.2 := by
  filter_upwards [p.state_recovery] with z e
  exact e.limUnder_eq

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
