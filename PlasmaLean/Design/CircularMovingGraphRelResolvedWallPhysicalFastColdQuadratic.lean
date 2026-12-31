/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdLocal

/-! # Eliminating the jump amplitude with the transition pressure -/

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

variable {ξ t Θ X Y A b s G : ℝ}

/-- Squaring captures the optimal arithmetic-geometric mean inequality
in the unknown jump. X is the weight of its squared jump in twice the
transition pressure. -/
theorem pressure_quadratic (x : 0 ≤ X) (y : X ≤ Θ)
    (h : ξ ∈ Icc (0:ℝ) 57.6) (e : b^2 ≤ s + ξ)
    (m : 28.8*Θ + X*s/2 ≤ P) :
    (57.6-ξ) * (Θ*X) * b^2 ≤ P^2 := by
  let a := (28.8-ξ/2)*Θ
  let c := X*b^2/2
  have p : 0 ≤ Θ := x.trans y
  have i : 0 ≤ a := mul_nonneg (by linarith only [h.2]) p
  have j : 0 ≤ c := by unfold c; positivity
  have l : a+c ≤ P := by
    unfold a c
    linarith only [m,mul_le_mul_of_nonneg_left e x,mul_le_mul_of_nonneg_right y h.1]
  have u : (57.6-ξ)*(Θ*X)*b^2 = 4*a*c := by unfold a c; ring
  rw [u]
  exact le_trans (by linarith only [sq_nonneg (a-c)])
    (pow_le_pow_left₀ (add_nonneg i j) l 2)

/-- The factor t is the worst permitted cosine between nearby normals.
G prices the current in units of local pressure. -/
theorem quadratic_cost (x : 0 ≤ X) (y : X ≤ Θ)
    (h : ξ ∈ Icc (0:ℝ) 57.6) (e : b^2 ≤ s + ξ)
    (m : 28.8*Θ + X*s/2 ≤ P) (p : 0 ≤ P) (i : 0 ≤ G) (j : 0 < t)
    (c : K^2 ≤ (t*G)^2*(57.6-ξ)) (l : (t*A)^2 ≤ K^2 * (Θ * X)) :
    A * b ≤ G*P := by
  have w := pressure_quadratic x y h e m
  have v : 0 ≤ Θ * X := mul_nonneg (x.trans y) x
  have q := (mul_le_mul_of_nonneg_right (l.trans (mul_le_mul_of_nonneg_right c v))
    (sq_nonneg b)).trans (show (t*G)^2 * (57.6-ξ) * (Θ*X) * b^2 ≤
      (t*G)^2 * P^2 from by
        linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg (t*G))])
  apply le_of_mul_le_mul_left _ j
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  simpa only [mul_pow,mul_assoc] using q

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
