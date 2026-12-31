/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapShear

/-! # Certified directional tolerances at twelve to fifteen tesla -/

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

open Onset.Sensor Contract Burn Cuts Mild.Pulse.Spatial
variable {X Y : Space}
theorem sumSq_high (h : tesla v p ≤ 15) : sumSq v p ≤ 22293.16 := by
  have i := mul_le_mul_of_nonneg_right conversion.1.le (norm_nonneg (Onset.Sensor.exterior v p))
  have m : ‖Onset.Sensor.exterior v p‖ ≤ 15/0.14189272 :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 0.14189272)).mpr (i.trans h)
  unfold sumSq
  linarith only [pow_le_pow_left₀ (norm_nonneg _) m 2]

theorem sumSq_low (h : 12 ≤ tesla v p) : 14246.8 ≤ sumSq v p := by
  have i := mul_le_mul_of_nonneg_right conversion.2.le (norm_nonneg (Onset.Sensor.exterior v p))
  have m : 12/0.14189273 ≤ ‖Onset.Sensor.exterior v p‖ :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 0.14189273)).mpr (h.trans i)
  unfold sumSq
  linarith only [pow_le_pow_left₀ (by norm_num) m 2]

theorem convex_test {a b m : ℝ} (l : a ≤ m) (k : m ≤ b) (h : ξ^2 ≤ 2)
    (i : quadratic B ξ a ≤ 0) (j : quadratic B ξ b ≤ 0) : quadratic B ξ m ≤ 0 := by
  rcases (l.trans k).eq_or_lt with e|e
  · rwa [le_antisymm (k.trans_eq e.symm) l]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr e)).mp
  have w := mul_le_mul_of_nonneg_left i (sub_nonneg.mpr k)
  have x := mul_le_mul_of_nonneg_left j (sub_nonneg.mpr l)
  have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k))
    (mul_nonneg (sub_nonneg.mpr e.le) (mul_nonneg (sq_nonneg ξ)
      (show 0 ≤ 4-ξ^2 from by linarith only [h])))
  unfold quadratic at *
  linarith only [q,w,x]

theorem TwoMM.direction (a : TwoMM u) (h : p ∈ frontier (outsideRegion v))
    (k : tesla v p ≤ 15) : mismatch v p < 0.002312 := by
  by_contra! i
  have g := necessary u h (by norm_num) (a.outer p h) (by norm_num) i
  unfold quadratic at g
  linarith only [g,sumSq_high k,sq_nonneg (sumSq v p-22293.16)]

theorem jump_of_direction (u : Traces v) (h : p ∈ frontier (outsideRegion v))
    (m : tesla v p ∈ Icc (12:ℝ) 15) (s : mismatch v p ≤ 0.001568) :
    ‖u.weight p‖ ≤ 0.366 := by
  refine sufficient u h (by norm_num) s (by norm_num) ?_
  exact convex_test (sumSq_low m.1) (sumSq_high m.2) (by norm_num)
    (by norm_num [quadratic]) (by norm_num [quadratic])

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
