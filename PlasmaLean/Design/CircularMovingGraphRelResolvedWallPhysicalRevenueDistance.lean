/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueContact

/-! # Rescaling the exponential contact bound across a continuum of gaps -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

theorem price_rescaled (i : Fin 4) {P δ r l m : ℝ}
    (p : 0 < δ) (j : 0 < η) (q : 0 < r) :
    expPrice i P (r * δ) m (l * (r / η) ^ 2) * η ^ 2 =
      SI.light * (η ^ 2 + r * (l * WallDiffusion.endpoint P δ) +
        40 * ((η ^ 2 / r) * WallDiffusion.remainder i δ +
          (η / r) ^ 2 * WallDiffusion.streaming P δ + l * varianceCost P δ +
          (η ^ 2 / r) * (WallDiffusion.forcing P δ * m))) := by
  have := SI.rest_pos i
  unfold expPrice WallDiffusion.growth WallDiffusion.endpoint WallDiffusion.remainder
    WallDiffusion.streaming varianceCost WallDiffusion.forcing
  field_simp

theorem price_gaussian (i : Fin 4) {P δ r l m : ℝ}
    (a : 0 < P) (p : 0 < δ) (k : 0 ≤ m) (u : 0 ≤ l)
    (j : 0 < η) (q : r ∈ Icc η 1) :
    expPrice i P (r * δ) m (l * (r / η) ^ 2) ≤ expPrice i P δ m l / η ^ 2 := by
  have v := j.trans_le q.1
  have e : η ^ 2 ≤ η := by nlinarith only [j,q.1,q.2]
  have z := (div_le_one v).mpr (e.trans q.1)
  have w := (div_le_one v).mpr q.1
  have t : (η / r) ^ 2 ≤ 1 := (pow_le_one₀ (div_nonneg j.le v.le) w)
  rw [le_div_iff₀ (by positivity),price_rescaled i p j v,expPrice,WallDiffusion.growth]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (e.trans (q.1.trans q.2)) ?_)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) light_pos.le
  · exact mul_le_of_le_one_left (mul_nonneg u (WallDiffusion.endpoint_nonneg a p)) q.2
  exact add_le_add (add_le_add (add_le_add
    (mul_le_of_le_one_left (remainder_nonneg _ p) z)
    (mul_le_of_le_one_left (WallDiffusion.streaming_nonneg a _) t)) le_rfl)
    (mul_le_of_le_one_left (mul_nonneg (WallDiffusion.forcing_nonneg P p) k) z)

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
