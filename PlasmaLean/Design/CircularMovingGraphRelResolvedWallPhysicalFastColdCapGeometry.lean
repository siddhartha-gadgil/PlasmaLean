/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapField

/-! # Geometric hypotheses for a thin cold cap -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

/-- A finite local quadratic comparison at a boundary point p.
The centre z is outside, at a fraction t of the smoothing radius.
The assumptions only inspect the portion of the plasma within the ball. -/
structure Geometry (O : Set Space) (f : Space → ℝ) (z p n : Space) (r t L : ℝ) : Prop where
  radius : 0 < r
  depth : t ∈ Ico (0:ℝ) 1
  unit : ‖n‖ = 1
  centre : p-z = (r*t) • n
  slope : 0 ≤ L
  cost : L*r ≤ 0.001
  plasma : ∀ y ∈ O, y ∈ ball z r → -L/2 * ‖y-p‖^2 ≤ ⟪y-p,n⟫
  edge : ∀ y ∈ frontier O, y ∈ ball z r →
    ⟪y-p,n⟫ ≤ L/2 * ‖y-p‖^2 ∧ ⟪y-p,gradient f y⟫ ≤ L/2 * ‖y-p‖^2 ∧
    1/2 ≤ ⟪n,gradient f y⟫

theorem Geometry.boundary (g : Geometry O f z₀ p n r t L)
    (e : y₀ ∈ frontier O) (i : y₀ ∈ ball z₀ r) :
    ⟪vector p n L y₀,gradient f y₀⟫ ≤ 0 := by
  obtain ⟨j,k,l⟩ := g.edge y₀ e i
  have m := mul_nonneg g.slope (sq_nonneg ‖y₀-p‖)
  have b : speed p n L y₀ ≤ 0 := by unfold speed; linarith only [j,m]
  have a := mul_le_mul_of_nonpos_left l b
  rw [vector,inner_add_left,real_inner_smul_left,real_inner_smul_left,← neg_sub y₀ p,
    inner_neg_left]
  unfold speed at *
  linarith only [a,j,k,m]

theorem Geometry.div_bound (g : Geometry O f z₀ p n r t L) (i : y₀ ∈ ball z₀ r) :
    fieldDiv (vector p n L) y₀ ≤ 2.004 := by
  have a : dist p z₀ ≤ r := by
    rw [dist_eq_norm,g.centre,norm_smul,Real.norm_of_nonneg
      (mul_nonneg g.radius.le g.depth.1),g.unit,mul_one]
    exact mul_le_of_le_one_right g.radius.le g.depth.2.le
  have k : ‖y₀-p‖ ≤ 2*r :=
    (show ‖y₀-p‖ = dist y₀ p from (dist_eq_norm ..).symm).trans_le
      ((dist_triangle y₀ z₀ p).trans (by rw [dist_comm z₀ p]; linarith only [a,mem_ball.mp i]))
  have w := abs_real_inner_le_norm (y₀-p) n
  rw [g.unit,mul_one] at w
  rw [divergence _ _ _ _ g.unit]
  linarith only [g.cost,mul_le_mul_of_nonneg_left (abs_le.mp (w.trans k)).1 g.slope]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
