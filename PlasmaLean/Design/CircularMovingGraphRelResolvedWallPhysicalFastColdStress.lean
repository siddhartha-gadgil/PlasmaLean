/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdNumbers

/-! # Allowances for the three angular densities at a finite relative thickness -/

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

variable {s : Space →ₗ[ℝ] Space} {B Z : ℝ}

theorem packet_reserve (k : Moments) (p : 0 < l) (a : 0 ≤ P)
    (h : ∀ x, |⟪s x,x⟫| ≤ 1/128 * P * ‖x‖^2)
    (c : k.Q + 2*B^2*k.total ≤ 128*(1-Z)*k.Q)
    (u : Space) (b : ‖u‖ ≤ B) (d : |⟪j,u⟫| ≤ Z * k.count l P) :
    0 ≤ shape (k.count l (P + thirdTrace s)) j (k.adjust weights l) (axes s) u := by
  have i := k.total_pos
  have q := k.quad
  have v := abs_le.mp (trace_bound h)
  have f : -2*(1/128 * P) * B^2 ≤ ⟪s u,u⟫ - thirdTrace s * ‖u‖^2 := by
    have x := mul_le_mul_of_nonneg_right v.2 (sq_nonneg ‖u‖)
    have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2)
      (show 0 ≤ (1:ℝ)/128 * P from by positivity)
    linarith only [(abs_le.mp (h u)).1,x,y]
  have r := (abs_le.mp d).1
  rw [Moments.count] at r
  field_simp at r
  rw [shape,Moments.count,Moments.adjusted,deviator]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right r q.le,mul_le_mul_of_nonneg_right f i.le,
    mul_le_mul_of_nonneg_right v.1 q.le,mul_le_mul_of_nonneg_right c a]

theorem packet_density {m : Matched.Seed} {d : ℝ} (k : Moments)
    (p : 0 < l) (a : 0 ≤ P) (m₀ : 0 ≤ d)
    (h : ∀ x, |⟪s x,x⟫| ≤ 1/128 * P * ‖x‖^2)
    (c : k.Q + 2*B^2*k.total ≤ 128*(1-Z)*k.Q)
    (w : ∀ u : Space, m.packet.f u ≠ 0 → ‖u‖ ≤ B)
    (f : ∀ u : Space, m.packet.f u ≠ 0 → |⟪j,u⟫| ≤ Z * k.count l P)
    (u : Space) :
    0 ≤ Layer.density m.packet d l (k.count l (P + thirdTrace s))
      j (k.adjust weights l) (axes s) u := by
  by_cases z : m.packet.f (l⁻¹ • u) = 0
  · simp [Layer.density,z]
  exact mul_nonneg (mul_nonneg (by positivity) (m.packet.p _))
    (packet_reserve k p a h c _ (w _ z) (f _ z))

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
