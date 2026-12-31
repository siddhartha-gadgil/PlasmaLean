/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapInterval

/-! # Additional lower bounds imposed by a ceiling on the exterior trace -/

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
theorem jump_floor (u : Traces v) (h : p ∈ frontier (outsideRegion v))
    (k : tesla v p ≤ 15) : 0.272785 < ‖u.weight p‖ := by
  by_contra! i
  have g := (field_lower u h (by norm_num) (by norm_num) i).trans k
  linarith only [g,conversion.1]

/-- The same upper bound on the field gives a lower bound on the value
of G that can pass this particular sufficient test. -/
theorem Conditions.price_floor {G : ℝ} (a : Conditions u r G)
    (h : p ∈ frontier (outsideRegion v)) (k : tesla v p ≤ 15) :
    0.166039 < G := by
  linarith only [jump_floor u h k,a.jump p h]

theorem two_of_twelve (u : Traces v) (d : Separate v 0.0001)
    (a : Secants (inside v) u.f 700) (b : Secants (outsideRegion v) u.g 10)
    (i : ∀ y ∈ frontier (inside v), ‖u.weight y‖ ≤ 4.93)
    (m : ∀ y ∈ frontier (outsideRegion v), tesla v y ∈ Icc (12:ℝ) 15)
    (s : ∀ y ∈ frontier (outsideRegion v), mismatch v y ≤ 0.001568) :
    TwoMM u :=
  ⟨d,a,b,i,fun y h => jump_of_direction u h (m y h) (s y h)⟩

theorem TwoMM.sharp_shear (a : TwoMM u) (h : p ∈ frontier (outsideRegion v))
    (k : tesla v p ≤ 15) : mismatch v p < 0.00231127 := by
  by_contra! i
  have g := necessary u h (by norm_num) (a.outer p h) (by norm_num) i
  unfold quadratic at g
  linarith only [g,sumSq_high k,sq_nonneg (sumSq v p-22293.16)]

theorem tight_shear (u : Traces v) (h : p ∈ frontier (outsideRegion v))
    (m : tesla v p = 15) (s : mismatch v p ≤ 0.00231125) :
    ‖u.weight p‖ ≤ 0.366 := by
  have i := mul_le_mul_of_nonneg_right conversion.2.le (norm_nonneg (Onset.Sensor.exterior v p))
  have z : 15/0.14189273 ≤ ‖Onset.Sensor.exterior v p‖ :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 0.14189273)).mpr (m.ge.trans i)
  have j : 22293.15 ≤ sumSq v p := by
    unfold sumSq
    linarith only [pow_le_pow_left₀ (by norm_num) z 2]
  refine sufficient u h (by norm_num) s (by norm_num) ?_
  exact convex_test j (sumSq_high m.le) (by norm_num)
    (by norm_num [quadratic]) (by norm_num [quadratic])

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
