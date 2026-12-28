/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridAdapted

/-! # A genuine discrete martingale for every smooth kinetic reward -/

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

/-- On this one path law, compensation by the conditional occupation
integrals of the measured relativistic generator produces a martingale
at all scheduled instants. -/
theorem martingale (h : u ∈ tests y i) :
    Martingale (compensated L u) observations H := by
  have := p.finite
  apply martingale_of_setIntegral_eq_succ (p.adapted h)
    (fun n => (p.reward_int h n).sub (p.accrued_int h n))
  intro n V m
  rw [observations,Filtration.piLE_eq_comap_frestrictLe] at m
  obtain ⟨U,b,rfl⟩ := m
  change (∫ w in past n ⁻¹' U, u.1 (w n) - accrued L u n w ∂H) =
    ∫ w in past n ⁻¹' U, u.1 (w (n+1)) - (accrued L u n w + prediction L u.2.1 n w) ∂H
  have j : Integrable (fun w => accrued L u n w + prediction L u.2.1 n w) H :=
    p.accrued_int h (n+1)
  rw [integral_sub (p.reward_int h n).restrict (p.accrued_int h n).restrict,
    integral_sub (p.reward_int h (n+1)).restrict j.restrict,
    integral_add (p.accrued_int h n).restrict (p.drift_int h n).restrict,p.change_event h b]
  ring

/-- Every smooth time-dependent position and momentum tensor observes
the same compensated martingale law. -/
theorem tensor_martingale (a : ContDiff ℝ ∞ α) (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) :
    Martingale (compensated L (tensor y i α φ ψ)) observations H :=
  p.martingale (tensor_mem y i a f g)

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
