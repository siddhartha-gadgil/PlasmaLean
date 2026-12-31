/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNormal

/-! # Linear angular dependence of spatial and electric transport -/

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

open Average Rel.Collision

theorem drag_point (χ : Weight) (m q : Fin 6 → ℝ) (E B : Flight.Field)
    (t : ℝ) (x : Space) (i : Fin 6) (u : Space) :
    drag χ m q E B t (x, i, u) = -fderiv ℝ (χ i) (t, x, u)
      (0, V (m i) u, q i • (E.val t x + cross (V (m i) u) (B.val t x))) := by
  unfold drag timeSlope eval stream Flight.force
  rw [Pi.sub_apply, ← map_sub, ← map_neg]
  simp

/-- In the Lorentz derivative the magnetic term vanishes identically
and the electric term only sees a radial derivative. -/
theorem drag_normal (h : RadialTrial χ) (m q : Fin 6 → ℝ) (E B : Flight.Field)
    (t : ℝ) (x : Space) (i : Fin 6) {u p : Space} (a : ‖u‖ = ‖p‖) :
    drag χ m q E B t (x, i, u) = -fderiv ℝ (χ i) (t, x, p)
      (0, (Rel.Collision.H (m i) p)⁻¹ • u, (q i * ⟪u, E.val t x⟫ / ‖p‖ ^ 2) • p) := by
  have o : ⟪u, cross (V (m i) u) (B.val t x)⟫ = 0 := by
    unfold V
    rw [← crossBilinear_apply, map_smul, smul_apply, real_inner_smul_right,
      crossBilinear_apply, inner_cross_left_self, mul_zero]
  rw [drag_point, h.normal _ _ _ _ _ a, real_inner_smul_right, inner_add_right, o, add_zero]
  simp only [V, Rel.Collision.H, a]

theorem dipole (h : RadialTrial χ) (m q : Fin 6 → ℝ) (E B : Flight.Field) (t : ℝ) :
    Dipole (drag χ m q E B t) := by
  intro x i p θ
  let G : Space →ₗ[ℝ] (ℝ × Point) := {
    toFun := fun u => (0, (Rel.Collision.H (m i) p)⁻¹ • u, (q i * ⟪u, E.val t x⟫ / ‖p‖ ^ 2) • p)
    map_add' := fun u v => by simp [inner_add_left, mul_add, add_div, add_smul, smul_add]
    map_smul' := fun c u => by
      simp only [real_inner_smul_left, RingHom.id_apply, Prod.smul_mk, smul_zero, smul_smul]
      rw [mul_comm _ c, mul_left_comm (q i) c, ← mul_div_assoc] }
  let A := (fderiv ℝ (χ i) (t, x, p)).toLinearMap.comp G
  have d (u : Space) (a : ‖u‖ = ‖p‖) : drag χ m q E B t (x, i, u) = -A u :=
    h.drag_normal m q E B t x i a
  have j (k : Turn) := d (Bath.turn θ k p) ((turnLinear θ k).norm_map _)
  simp only [j, d p rfl, Finset.sum_neg_distrib, ← map_sum, Bath.turn_sum, map_smul,
    smul_eq_mul, mul_neg]

theorem rest (h : RadialTrial χ) (m q : Fin 6 → ℝ) (E B : Flight.Field) (t : ℝ)
    (x : Space) (i : Fin 6) : drag χ m q E B t (x, i, 0) = 0 := by
  rw [h.drag_normal _ _ _ _ _ _ _ (p := 0) rfl]
  simp only [smul_zero, neg_eq_zero]
  exact map_zero _

end RadialTrial
end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
