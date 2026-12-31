/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionPoint

/-! # Only occupation in the derivative strip contributes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {d : ℝ} {S : Set Space}

def stripStates (S : Set Space) : Set Kinetic.State := {z | z.2.1 ∈ S}

theorem stripStates_meas (m : MeasurableSet S) : MeasurableSet (stripStates S) :=
  (measurable_fst.comp measurable_snd) m

theorem strip_bound (g : Localized χ S d) (s : ContDiff ℝ ∞ χ)
    (a : Rate y i α) (hd : 0 < d) (ha : 0 < α) (hp : 0 < P) (hr : 0 < r)
    (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) :
    |(corrected y i χ α r P).2.1 z| ≤ r * remainder i d +
      gain α * (stripStates S).indicator
        (fun z => streaming P d + forcing P d * ‖lorentz y i z‖) z := by
  by_cases t : z ∈ stripStates S
  · rw [indicator_of_mem t]
    exact majorant g s a hd ha hp hr z h
  rw [indicator_of_notMem t, mul_zero, add_zero]
  refine le_trans ?_ (mul_nonneg hr.le (remainder_nonneg i hd))
  by_cases k : z.2.2 = 0
  · rw [at_zero y i χ α r P z k, abs_zero]
  refine (drift_bound y i s ha hr hp z h (a _ k)).trans ?_
  change z.2.1 ∉ S at t
  simp [g.grad_zero _ t, g.hess_zero _ t]

def residence (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Set Space) :=
  (occupied D y i 0 10).real (stripStates S)

def acceleration (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Set Space) :=
  ∫ z in stripStates S, ‖lorentz y i z‖ ∂occupied D y i 0 10

/-- This cost does not contain a rate. The weak test bound multiplies it
by the light speed divided by twice the scattering coefficient. -/
def localCost (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Set Space) (P d : ℝ) :=
  streaming P d * residence D y i S + forcing P d * acceleration D y i S

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
