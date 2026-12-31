/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeCubic

/-! # Using radial velocity and a weighted virial inequality -/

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

namespace EdgePrice

def priceFactor (t : ℝ) := (3.5/0.997)*Cap.depth t

theorem positive (i : t ∈ Ico (0:ℝ) 1) : 0 < priceFactor t :=
  mul_pos (by norm_num) (depth_pos i)

theorem radial_jet (a : 0 < r) (i : ‖y₀‖ < r) :
    let H := (height r y₀)⁻¹
    r * ‖fderiv ℝ (Mollifier.density r) y₀‖ ≤ (2*H^2-H) * Mollifier.density r y₀ := by
  intro H
  have u : H * (1-(‖y₀‖/r)^2) = 1 :=
    inv_mul_cancel₀ ((height_pos a).mpr i).ne'
  have v : 2*H^2*(‖y₀‖/r) ≤ 2*H^2-H := by
    linarith only [congrArg (fun x => H*x) u,sq_nonneg (H-H*(‖y₀‖/r))]
  have n := Mollifier.nonneg a y₀
  have c : 0 ≤ 2/r^2 * (height r y₀)⁻¹ ^ 2 * Mollifier.density r y₀ := by positivity
  rw [kernel_jet,norm_smul,norm_neg,Real.norm_of_nonneg c,innerSL_apply_norm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right v n)
  change r * (2/r^2 * H^2 * Mollifier.density r y₀ * ‖y₀‖) = _
  field_simp

theorem shifted_scalar {A u : ℝ} (p : 0 < r) (a : t ∈ Ico (0:ℝ) 1)
    (b : h * (1-u^2/r^2) = 1)
    (i : 0.997 * (u^2-(r*t)^2) ≤ 2*A) :
    2 * h^2 - h ≤ (3.5 * Cap.depth t - 1)^2 / 6 + priceFactor t * (2/r^2*h^2*A) := by
  have q := depth_pos a
  have e : Cap.depth t * (1-t^2) = 1 :=
    inv_mul_cancel₀ (inv_pos.mp q).ne'
  have l : Cap.depth t * h^2 * ((u^2-(r*t)^2)/r^2) = h^2 - Cap.depth t*h := by
    rw [sub_div,mul_pow,mul_div_cancel_left₀ (t^2) (pow_ne_zero 2 p.ne')]
    linarith only [congrArg (fun x => Cap.depth t*h*x) b,congrArg (fun x => h^2*x) e]
  have j := mul_le_mul_of_nonneg_left i
    (show 0 ≤ priceFactor t * h^2/r^2 from div_nonneg
      (mul_nonneg (positive a).le (sq_nonneg _)) (sq_nonneg _))
  refine le_trans ?_ (add_le_add le_rfl (le_trans j (le_of_eq (by ring))))
  unfold priceFactor
  rw [show 3.5 / (0.997:ℝ) * Cap.depth t * h^2/r^2 * (0.997*(u^2-(r*t)^2)) =
      3.5 * (Cap.depth t * h^2 * ((u^2-(r*t)^2)/r^2)) from by ring,l]
  linarith only [sq_nonneg (3*h-(3.5*Cap.depth t-1))]

theorem power (g : Geometry O f z₀ p n r t L) (a : y₀ ∈ O)
    (i : y₀ ∈ ball z₀ r) :
    r * ‖fderiv ℝ (Mollifier.density r) (z₀-y₀)‖ ≤
      (3.5 * Cap.depth t-1)^2/6 * Mollifier.density r (z₀-y₀) + priceFactor t *
        fderiv ℝ (Mollifier.density r) (z₀-y₀) (vector p n L y₀) := by
  have s : ‖z₀-y₀‖ < r := by rwa [← dist_eq_norm,dist_comm]
  have m := (height_pos g.radius).mpr s
  have x := radial_jet g.radius s
  have e : ((Mollifier.height r (z₀-y₀))⁻¹) * (1-‖z₀-y₀‖^2/r^2) = 1 := by
    rw [← div_pow]
    exact inv_mul_cancel₀ m.ne'
  refine x.trans ?_
  have k := mul_le_mul_of_nonneg_right (shifted_scalar g.radius g.depth e (g.direction a i))
    (Mollifier.nonneg g.radius (z₀-y₀))
  rw [kernel_jet]
  refine le_trans k (le_of_eq ?_)
  simp
  rw [inner_sub_left]
  ring

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
