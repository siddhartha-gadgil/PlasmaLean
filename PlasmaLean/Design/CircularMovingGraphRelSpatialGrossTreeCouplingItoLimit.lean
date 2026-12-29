/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoMajorant

/-! # Vanishing angular approximation error on the measured occupation -/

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
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

theorem Ledger.residual_int (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) (n : ℕ) :
    Integrable (energy (residual y i u G (leftMark n))) Q := by
  obtain ⟨_,h,k⟩ := p.residual_major m b j d
  exact h.mono' (residual_meas m j d n).aestronglyMeasurable (k.mono fun _ e => e n)

theorem Ledger.residual_limit (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) :
    Tendsto (fun n => ∫ z, energy (residual y i u G (leftMark n)) z ∂Q) atTop (𝓝 0) := by
  obtain ⟨f,h,k⟩ := p.residual_major m b j d
  have e := tendsto_integral_of_dominated_convergence f
    (fun n => (residual_meas m j d n).aestronglyMeasurable) h
    (fun n => k.mono fun _ e => e n) (p.residual_zero d)
  simpa using e

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
