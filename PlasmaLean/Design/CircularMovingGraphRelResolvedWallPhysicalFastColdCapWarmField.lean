/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapMild

/-! # A directional virial field for the warm transition -/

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

/-- Stretch separately along the test direction and in all directions
to control directional variation of the probability kernel. -/
def stretch (v x : Space) := (1.29 * ⟪x,v⟫) • v + (-0.267:ℝ) • ((0:Space)-x)

theorem stretch_regular (v : Space) : ContDiff ℝ 1 (stretch v) := by
  unfold stretch
  exact ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).smul contDiff_const).add
    (by fun_prop)

theorem stretch_div (e : ‖n‖ = 1) (p : Space) : fieldDiv (stretch n) p = 2.091 := by
  have a := ((hasFDerivAt_id (𝕜:=ℝ) p).inner ℝ
    (hasFDerivAt_const n p)).const_mul (1.29:ℝ)
  unfold stretch
  erw [Ray.split_div a.differentiableAt (differentiableAt_const (-0.267:ℝ)) n 0,a.fderiv]
  simp [fderivInnerCLM_apply,e]
  norm_num

theorem stretch_scalar (x y : ℝ) :
    2*|y| ≤ 0.487*(1-x)^2 + 0.534*x + 2.58*y^2 := by
  linarith only [sq_nonneg (x-0.22/0.487),sq_nonneg (|y|-1/2.58),sq_abs y]

theorem stretch_jet (a : 0 < r) (x v : Space) :
    r * |fderiv ℝ (Mollifier.density r) x v| +
      fderiv ℝ (Mollifier.density r) x (stretch v x) ≤ 0.487 * Mollifier.density r x := by
  rcases lt_or_ge ‖x‖ r with i|i
  · have q := (height_pos a).mpr i
    have w := Mollifier.nonneg a x
    have c := stretch_scalar ((‖x‖/r)^2) (⟪x,v⟫/r)
    rw [abs_div,abs_of_pos a] at c
    rw [kernel_jet,stretch]
    simp [
      inner_add_right,real_inner_smul_right,zero_sub,abs_mul,abs_neg,
      abs_of_nonneg w,abs_of_nonneg (show 0 ≤ 2/r^2 from by positivity)]
    have m := mul_le_mul_of_nonneg_right c
      (show 0 ≤ (height r x)⁻¹^2 * Mollifier.density r x from by positivity)
    have d : 1-(‖x‖/r)^2 = height r x := rfl
    rw [d] at m
    field_simp at m ⊢
    linarith only [m]
  simp [kernel_jet_zero a i,Mollifier.zero a i]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
