/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthTangent
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceOff

/-! # Pointwise transition cost from local bounds on each jump -/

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

variable {O : Set Space} {f : Space → ℝ} {z : Space} {H : ℝ}

def JumpBudget (O : Set Space) (f : Space → ℝ) (r H : ℝ) : Prop :=
  ∀ z ∈ cthickening (r+r) (frontier O), f z ≤ H

theorem scalar_cost (p : 0 < r) (s : Squared f) (m : JumpBudget O f r H)
    (u : z ∈ cthickening r (frontier O)) :
    scalar r f z ≤ H := by
  obtain ⟨K,_,l⟩ := s.uniform
  have i := integral_mono ((l K le_rfl).integrable p z) ((Mollifier.shift p z).const_mul H)
    (fun y => show f y * Mollifier.density r (z-y) ≤ H * Mollifier.density r (z-y) by
      by_cases j : ‖z-y‖ < r
      · apply mul_le_mul_of_nonneg_right _ (Mollifier.nonneg p _)
        apply m
        apply thickening_subset_cthickening
        apply thickening_cthickening_subset r p.le
        exact mem_thickening_iff.mpr ⟨z,u,by rwa [dist_comm,dist_eq_norm]⟩
      simp [Mollifier.zero p (le_of_not_gt j)])
  rwa [integral_const_mul,integral_sub_left_eq_self,Mollifier.probability p,mul_one] at i

theorem transition_cost (p : 0 < r) (s : Squared f) (m : JumpBudget O f r H)
    (o : MeasurableSet O) (z : Space) :
    transition r O f z ≤ fraction r O z * (1 - fraction r O z) * H := by
  have a := Mollifier.range p O z
  by_cases u : z ∈ cthickening r (frontier O)
  · exact mul_le_mul_of_nonneg_left (scalar_cost p s m u)
      (mul_nonneg a.1 (sub_nonneg.mpr a.2))
  rw [transition,Residual.fraction_off p o u]
  split <;> simp

theorem jump_budget (s : Squared f) (k : IsCompact (closure O))
    (m : ∀ z ∈ frontier O, f z < H) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), JumpBudget O f r H := by
  have i := k.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t,p,b⟩ := i.exists_cthickening_subset_open
    (isOpen_lt s.smooth.continuous (continuous_const (y:=H))) m
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with r l z hz
  exact le_of_lt (b (cthickening_mono (by linarith [l.2] : r+r ≤ t) _ hz))

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
