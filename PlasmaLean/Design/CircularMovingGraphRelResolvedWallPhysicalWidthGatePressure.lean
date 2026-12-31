/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthTransition
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthGateCount

/-! # Separation and the full pressure range for the smoothed launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {z : Space}

/-- Only a single transition can contribute at any point. -/
def Apart (v : Device τ β) (r : ℝ) : Prop :=
  cthickening (r+r) (closure (inside v)) ⊆ outsideRegion v

theorem apart_eventually (v : Device τ β) : ∀ᶠ r in 𝓝[>] (0 : ℝ), Apart v r := by
  obtain ⟨a,p,k⟩ := v.v.dom.ci.exists_cthickening_subset_open v.v.dom.oo v.v.nested
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with r h
  exact (cthickening_mono (by linarith [h.2] : r+r ≤ a) _).trans k

theorem Apart.split (a : Apart v r) (p : 0 < r) (z : Space) :
    fraction r (inside v) z = 0 ∨ fraction r (outsideRegion v) z = 1 := by
  by_cases g : ∃ w ∈ ball z r, w ∈ inside v
  · obtain ⟨w,t,b⟩ := g
    right
    apply fraction_inside p
    intro x h
    have j := (dist_triangle x z w).trans_lt (add_lt_add (mem_ball.mp h)
      ((dist_comm _ _).trans_lt (mem_ball.mp t)))
    exact a (thickening_subset_cthickening _ _
      (ball_subset_thickening (subset_closure b) (r+r) (mem_ball.mpr j)))
  exact Or.inl (fraction_outside p v.v.dom.oi.measurableSet (fun w t k => g ⟨w,t,k⟩))

theorem outer_cost (p : 0 < r) (k : JumpBudget (outsideRegion v) J.G r 5.9)
    (e : fraction r (inside v) z = 0) :
    J.pressure r z ≤ 31.75 * fraction r (outsideRegion v) z := by
  have t := transition_cost p J.last k v.v.dom.oo.measurableSet z
  rw [Gaps.pressure,Mollifier.trial,
    show transition r (inside v) J.F z = 0 by simp [transition,e],e]
  nlinarith only [t,sq_nonneg (fraction r (outsideRegion v) z)]

theorem pressure_cap (p : 0 < r) (a : Apart v r)
    (h : JumpBudget (inside v) J.F r 6.4) (k : JumpBudget (outsideRegion v) J.G r 5.9)
    (z : Space) : J.pressure r z ≤ 32 * fraction r (outsideRegion v) z := by
  rcases a.split p z with e|e
  · exact (outer_cost p k e).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Mollifier.range p _ _).1)
  have t := transition_cost p J.first h v.v.dom.oi.measurableSet z
  rw [Gaps.pressure,Mollifier.trial,
    show transition r (outsideRegion v) J.G z = 0 by simp [transition,e],e]
  nlinarith only [t,sq_nonneg (1 - fraction r (inside v) z)]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
