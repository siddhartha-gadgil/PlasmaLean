/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdTwenty
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCancellation

/-! # A local dilation adapted to a curved face -/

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

/-- Twice the normal stretching of a tangent direction. The quadratic
correction keeps the test pointing away from the plasma on the interface. -/
def speed (p n : Space) (L : ℝ) (y : Space) :=
  ⟪y-p,n⟫ / 2 - L*‖y-p‖^2

def vector (p n : Space) (L : ℝ) (y : Space) :=
  speed p n L y • n + (-(1/2):ℝ) • (p-y)

theorem speed_regular (p n : Space) (L : ℝ) : ContDiff ℝ 1 (speed p n L) := by
  unfold speed
  exact ((((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).div_const 2).sub
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

theorem vector_regular (p n : Space) (L : ℝ) : ContDiff ℝ 1 (vector p n L) :=
  ((speed_regular p n L).smul contDiff_const).add
    (by fun_prop)

theorem speed_derivative (p n y : Space) (L : ℝ) (u : ‖n‖ = 1) :
    fderiv ℝ (speed p n L) y n = 1/2 - 2*L*⟪y-p,n⟫ := by
  have j := (hasFDerivAt_id (𝕜:=ℝ) y).sub_const p
  have a := (j.inner ℝ (hasFDerivAt_const n y)).mul (hasFDerivAt_const (𝕜:=ℝ) (1/2:ℝ) y)
  have k := (hasStrictFDerivAt_norm_sq (y-p)).hasFDerivAt.comp y j
  have v := a.sub (k.const_mul L)
  have e : speed p n L = (fun t => ⟪t-p,n⟫ * (1/2:ℝ) -
      L * ((fun v : Space => ‖v‖^2) ∘ (fun z : Space => z-p)) t) := by
    ext t
    simp [speed,div_eq_mul_inv]
  rw [e]
  erw [v.fderiv]
  simp [fderivInnerCLM_apply,two_smul,inner_sub_left,u]
  ring

theorem divergence (p n y : Space) (L : ℝ) (u : ‖n‖ = 1) :
    fieldDiv (vector p n L) y = 2 - 2*L*⟪y-p,n⟫ := by
  unfold vector
  rw [Ray.split_div ((speed_regular p n L).differentiable (by norm_num) y)
    (differentiableAt_const (-(1/2):ℝ)) n p,speed_derivative p n y L u]
  simp
  ring

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
