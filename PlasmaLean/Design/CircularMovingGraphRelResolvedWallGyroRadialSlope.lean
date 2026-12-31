/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialRate

/-! # Logarithmic slope of the regularized frequency ratio -/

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
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α k : ℝ} {p j : Space} {z : Kinetic.State}

private theorem scalar_slope {s u v f g c t : ℝ} (pu : 0 < u) (pv : 0 < v)
    (h : f * (u * (v⁻¹ * t) + v * (u⁻¹ * t)) + u * v * g = c * (4 * s * t))
    (h₀ : f * (u * v) = c * s ^ 2) :
    s * g = f * (4 - s / u ^ 2 - s / v ^ 2) * t := by
  apply mul_left_cancel₀ (mul_pos pu pv).ne'
  calc
    u * v * (s * g) =
        s * (f * (u * (v⁻¹ * t) + v * (u⁻¹ * t)) + u * v * g) -
          s * f * (u * (v⁻¹ * t) + v * (u⁻¹ * t)) := by ring
    _ = 4 * (f * (u * v)) * t - s * f * (u * (v⁻¹ * t) + v * (u⁻¹ * t)) := by
      rw [h, h₀]
      ring
    _ = _ := by
      field_simp
      ring

/-- The exact formula still holds at zero momentum. -/
theorem ratio_rate (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) (p j : Space) :
    ‖p‖ ^ 2 * fderiv ℝ (ratio i α r k) p j =
      ratio i α r k p * (4 - ‖p‖ ^ 2 / Collision.H (SI.rest i) p ^ 2 -
        ‖p‖ ^ 2 / Collision.H r p ^ 2) * ⟪p, j⟫ :=
  scalar_slope (H_pos (SI.rest_pos i) p) (H_pos h p) (ratio_rate_raw i a h k p j)
    (congrFun (ratio_cleared i a h k) p)

/-- The two shell energies reduce the fourth-order logarithmic slope. -/
theorem ratio_slope (i : Fin 4) (h : 0 < r) (p : Space) :
    4 - ‖p‖ ^ 2 / Collision.H (SI.rest i) p ^ 2 - ‖p‖ ^ 2 / Collision.H r p ^ 2 ∈
      Icc (2 : ℝ) 4 := by
  have b {m : ℝ} (e : 0 < m) : ‖p‖ ^ 2 / Collision.H m p ^ 2 ∈ Icc (0 : ℝ) 1 := by
    have v := H_pos e p
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    rw [H_sq]
    linarith only [sq_nonneg m]
  obtain ⟨u, v⟩ := b (SI.rest_pos i)
  obtain ⟨l, t⟩ := b h
  constructor <;> linarith only [u, v, l, t]

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
