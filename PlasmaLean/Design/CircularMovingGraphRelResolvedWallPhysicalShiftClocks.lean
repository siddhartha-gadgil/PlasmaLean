/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftMarkOrder

/-! # Compare the exposure parameter and the individual species scale -/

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

variable {H h Z : ℝ}

theorem clocks (p : 0 < H) (q : 0 < s) (e : η ∈ Ioc (0 : ℝ) 1)
    (m : 1 / s ≤ H) (w : η ^ 2 / H ≤ t) (v : (H / η) ^ 2 ≤ 1 / t ^ 2) :
    t ∈ Ioc (0:ℝ) s ∧ H / t ≤ (H / η) ^ 2 := by
  have a := e.1
  have b := (div_pos (sq_pos_of_pos a) p).trans_le w
  have n : H / η ≤ 1 / t := by
    rw [← one_pow 2, ← div_pow] at v
    exact le_of_sq_le_sq v (by positivity)
  have k := (div_le_div_iff₀ a b).mp n
  have j := (div_le_iff₀ q).mp m
  rw [one_mul] at k
  refine ⟨⟨b,(mul_le_mul_iff_right₀ p).mp (k.trans (e.2.trans j))⟩,?_⟩
  rw [div_pow,div_le_div_iff₀ b (sq_pos_of_pos a),sq H,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' p).mp w) p.le

theorem choose_clock (s h Z : ℝ) :
    ∃ H > (0:ℝ), 1 ≤ H ∧ 1 / s ≤ H ∧ h ≤ H ∧ Z ≤ H ^ 2 := by
  let H := max (max 1 (1 / s)) (max h Z)
  have e : 1 ≤ H := (le_max_left ..).trans (le_max_left ..)
  exact ⟨H,zero_lt_one.trans_le e,e,(le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..),
    ((le_max_right ..).trans (le_max_right ..)).trans
      (by nlinarith only [e] : H ≤ H ^ 2)⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
