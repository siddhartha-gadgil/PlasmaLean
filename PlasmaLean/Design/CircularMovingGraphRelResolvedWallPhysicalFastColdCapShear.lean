/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapTesla

/-! # A quadratic certificate for simultaneous field and direction bounds -/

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
/-- The sum of the squared trace strengths is fixed by the exterior
strength and pressure. -/
def sumSq (v : Device τ β) (p : Space) := 2 * ‖Onset.Sensor.exterior v p‖^2 - 57.6

def mismatch (v : Device τ β) (p : Space) := shear (v.v.G p) (Onset.Sensor.exterior v p)

def quadratic (B c m : ℝ) :=
  4*(m-B^2)^2 - (2-c^2)^2*(m^2-57.6^2)

theorem sumSq_bounds (u : Traces v) (h : p ∈ frontier (outsideRegion v)) :
    57.6 ≤ sumSq v p ∧
    0 ≤ mismatch v p ∧
    ‖u.weight p‖^2 = sumSq v p -
      (2-(mismatch v p)^2) * (‖v.v.G p‖ * ‖Onset.Sensor.exterior v p‖) ∧
    (sumSq v p)^2-57.6^2 = 4*(‖v.v.G p‖ * ‖Onset.Sensor.exterior v p‖)^2 := by
  let X := v.v.G p
  let Y := Onset.Sensor.exterior v p
  have a : ‖Y‖^2-‖X‖^2 = 57.6 := drop u h
  have w : sumSq v p = ‖Y‖^2 + ‖X‖^2 := by
    change 2*‖Y‖^2-57.6 = ‖Y‖^2+‖X‖^2
    linarith only [a]
  rw [w,weight_eq u h,shear_id]
  refine ⟨by linarith only [a,sq_nonneg ‖X‖],norm_nonneg _,?_,?_⟩
  · unfold mismatch X Y
    ring
  rw [← a]
  unfold X Y
  ring

theorem necessary (u : Traces v) (h : p ∈ frontier (outsideRegion v))
    (d : B^2 ≤ 57.6) (i : ‖u.weight p‖ ≤ B)
    (t : 0 ≤ ξ) (k : ξ ≤ mismatch v p) :
    quadratic B ξ (sumSq v p) ≤ 0 := by
  obtain ⟨m,_,a,b⟩ := sumSq_bounds u h
  have l := pow_le_pow_left₀ (norm_nonneg _) i 2
  have n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t k 2)
    (mul_nonneg (norm_nonneg (v.v.G p)) (norm_nonneg (Onset.Sensor.exterior v p)))
  have j : sumSq v p - B^2 ≤
      (2-ξ^2) * (‖v.v.G p‖ * ‖Onset.Sensor.exterior v p‖) := by
    linarith only [l,n,a]
  have w := pow_le_pow_left₀ (sub_nonneg.mpr (d.trans m)) j 2
  rw [quadratic,b]
  linarith only [w]

theorem sufficient (u : Traces v) (h : p ∈ frontier (outsideRegion v))
    (d : 0 ≤ B) (k : mismatch v p ≤ ξ) (e : ξ^2 ≤ 2)
    (g : quadratic B ξ (sumSq v p) ≤ 0) :
    ‖u.weight p‖ ≤ B := by
  obtain ⟨_,t,a,b⟩ := sumSq_bounds u h
  rw [quadratic,b] at g
  have q : 0 ≤ 2-ξ^2 := sub_nonneg.mpr e
  have j : sumSq v p - B^2 ≤
      (2-ξ^2) * (‖v.v.G p‖ * ‖Onset.Sensor.exterior v p‖) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
    linarith only [g]
  have n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t k 2)
    (mul_nonneg (norm_nonneg (v.v.G p)) (norm_nonneg (Onset.Sensor.exterior v p)))
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) d
  linarith only [a,j,n]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
