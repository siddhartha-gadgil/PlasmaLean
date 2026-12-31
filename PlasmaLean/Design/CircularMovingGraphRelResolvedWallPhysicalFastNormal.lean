/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTrial

/-! # Derivatives of an isotropic comparator in full phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


variable {χ : Weight}
namespace RadialTrial

variable {i : Fin 6} {t : ℝ} {x p u v w : Space}

theorem line (h : RadialTrial χ) (i : Fin 6) (t : ℝ) (x p v w : Space) :
    HasDerivAt (fun s : ℝ => χ i (t, x + s • v, p + s • w))
      (fderiv ℝ (χ i) (t, x, p) (0, v, w)) 0 := by
  have j (u y : Space) := ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add u
  have a := ((h.smooth i).differentiable one_ne_zero
    (t, x + (0:ℝ) • v, p + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) t).prodMk ((j x v).prodMk (j p w)))
  simpa only [Function.comp_def, one_smul, zero_smul, add_zero] using a

theorem tangent (h : RadialTrial χ) (i : Fin 6) (t : ℝ) (x : Space)
    (a : ⟪p, w⟫ = 0) : fderiv ℝ (χ i) (t, x, p) (0, 0, w) = 0 := by
  have e : (fun s : ℝ => χ i (t, x + s • (0 : Space), p + s • w)) =
      fun s : ℝ => χ i (t, x + s • (0 : Space), p + s • -w) := by
    funext s
    apply h.isotropic
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_add_sq_real, real_inner_smul_right, a]
  have b := h.line i t x p 0 w
  rw [e] at b
  have q := b.unique (h.line i t x p 0 (-w))
  rw [show ((0, 0, -w) : ℝ × Point) = -(0, 0, w) by simp, map_neg] at q
  linarith

theorem along (h : RadialTrial χ) (i : Fin 6) (t : ℝ) (x v : Space) (c : ℝ)
    (a : ‖u‖ = ‖p‖) :
    fderiv ℝ (χ i) (t, x, u) (0, v, c • u) =
      fderiv ℝ (χ i) (t, x, p) (0, v, c • p) := by
  have e : (fun s : ℝ => χ i (t, x + s • v, u + s • (c • u))) =
      fun s : ℝ => χ i (t, x + s • v, p + s • (c • p)) := by
    funext s
    apply h.isotropic
    have q (y : Space) : y + s • (c • y) = (1 + s * c) • y := by
      rw [add_smul, one_smul, smul_smul]
    rw [q, q, norm_smul, norm_smul, a]
  have b := h.line i t x u v (c • u)
  rw [e] at b
  exact b.unique (h.line i t x p v (c • p))

/-- At a fixed radius, transport can be computed using a single covector.
The formula also holds at zero momentum, where the momentum gradient vanishes. -/
theorem normal (h : RadialTrial χ) (i : Fin 6) (t : ℝ) (x v w : Space)
    (a : ‖u‖ = ‖p‖) :
    fderiv ℝ (χ i) (t, x, u) (0, v, w) =
      fderiv ℝ (χ i) (t, x, p) (0, v, (⟪u, w⟫ / ‖p‖ ^ 2) • p) := by
  let c := ⟪u, w⟫ / ‖p‖ ^ 2
  have o : ⟪u, w - c • u⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases b : u = 0
    · simp [b]
    rw [a, sub_eq_zero]
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 (a ▸ norm_ne_zero_iff.mpr b))).symm
  rw [← h.along i t x v c a, ← sub_eq_zero, ← map_sub]
  simpa using h.tangent i t x o

end RadialTrial
end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
