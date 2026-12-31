/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalMarks
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyMass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchScale

/-! # Persistence of a band of normal momenta near a regular point -/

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
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

/-- On one open patch the derivative stays nonzero on the entire
momentum band chosen with the normal at its centre. -/
theorem Local.normal (j : Local U G) (v : Bornology.IsBounded J₀) (p : 0 < n)
    (h : ∀ z ∈ J₀, n ≤ ‖z‖ ∧ n ≤ |⟪z, gradient j.φ j.origin⟫|) :
    ∃ V : Set Space, IsOpen V ∧ j.origin ∈ V ∧ V ⊆ G ∧
      ∀ x ∈ V, ∀ z ∈ J₀, n ≤ ‖z‖ ∧ n / 2 ≤ |fderiv ℝ j.φ x z| := by
  obtain ⟨N,d,b⟩ := v.exists_pos_norm_le
  let V := interior G ∩ (fderiv ℝ j.φ) ⁻¹' ball (fderiv ℝ j.φ j.origin) (n / 2 / N)
  refine ⟨V,isOpen_interior.inter (isOpen_ball.preimage
    (j.smooth.continuous_fderiv (by simp))),⟨j.inside,mem_ball_self (by positivity)⟩,
    inter_subset_left.trans interior_subset,?_⟩
  intro x a z w
  obtain ⟨k,u⟩ := h z w
  rw [real_inner_comm,inner_gradient_left] at u
  have m : dist (fderiv ℝ j.φ x) (fderiv ℝ j.φ j.origin) < n / 2 / N := a.2
  rw [dist_eq_norm] at m
  have r := ((fderiv ℝ j.φ x - fderiv ℝ j.φ j.origin).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_left (b z w) (norm_nonneg _)).trans ((lt_div_iff₀ d).mp m).le)
  change |fderiv ℝ j.φ x z - fderiv ℝ j.φ j.origin z| ≤ n / 2 at r
  rw [abs_sub_comm] at r
  refine ⟨k,?_⟩
  linarith only [u,r,abs_sub_abs_le_abs_sub (fderiv ℝ j.φ j.origin z) (fderiv ℝ j.φ x z)]

theorem shrink (p : 0 < s) : Tendsto (fun η => s * η) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x := s)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
  filter_upwards [eventually_mem_nhdsWithin] with η e
  exact mul_pos p e

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
