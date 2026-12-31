/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthSignal

/-! # A cap-independent current bound from the directional pressure -/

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

/-- A velocity component is controlled by a small constant plus its
momentum flux. This is a pointwise relativistic estimate. -/
theorem velocity {m A : ℝ} (pm : 0 < m) (a : 0 ≤ A) (b : 255 ≤ 4*A*m)
    (x p : Space) :
    |⟪x,Rel.Profile.speedVector m p⟫| ≤ A +
      (⟪x,p⟫ * ⟪x,Rel.Profile.speedVector m p⟫)/255 := by
  let H := m + shellK m p
  have l : m ≤ H := le_add_of_nonneg_right (shellK_nonneg _ _)
  have h := pm.trans_le l
  let V := ⟪x,Rel.Profile.speedVector m p⟫
  have j : ⟪x,p⟫ = H * V := by
    change ⟪x,p⟫ = H * ⟪x,H⁻¹ • p⟫
    rw [real_inner_smul_right,mul_inv_cancel_left₀ h.ne']
  change |V| ≤ A + (⟪x,p⟫ * V)/255
  rw [j]
  have z : 255 ≤ 4*A*H := b.trans (mul_le_mul_of_nonneg_left l (by positivity))
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg (2*H*|V| - 255),sq_abs V,z,
    congrArg (fun r : ℝ => H^2 * r) (sq_abs V)]

theorem flux_le {m A : ℝ} {f : Space → ℝ} (e : Envelope Rₘ C f)
    (pm : 0 < m) (a : 0 ≤ A) (b : 255 ≤ 4*A*m) (x : Space) :
    |flux f m x| ≤ A * (∫ p, f p) + pressure f m x / 255 := by
  have s : Continuous (Rel.Profile.speedVector m) :=
    (Continuous.inv₀ (continuous_const.add (shellK_smooth pm).continuous)
      (fun t => (add_pos_of_pos_of_nonneg pm (shellK_nonneg m t)).ne')).smul continuous_id
  have j := e.continuous.integrable_of_hasCompactSupport (μ:=volume) e.compact
  have k : Integrable (fun p => f p * (⟪x,p⟫*⟪x,Rel.Profile.speedVector m p⟫)) :=
    (e.continuous.mul ((continuous_const.inner continuous_id).mul
    (continuous_const.inner s))).integrable_of_hasCompactSupport
    (μ:=volume) e.compact.mul_right
  rw [flux,pressure,← integral_const_mul,← integral_div,← integral_add (j.const_mul A) (k.div_const _)]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((j.const_mul _).add (k.div_const _))
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (e.value p).1]
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left (velocity pm a b x p) (e.value p).1]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
