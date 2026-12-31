/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialInventory

/-! # A lower bound on the inventory increment in the outermost layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open Kernel Resolved Resolved.WallPhysical
open Resolved.WallPhysical.Fast
open Mild.Pulse.Spatial

variable {c ε w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x (chargeUnit ε) M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

/-- The estimate uses only one thirtieth of the logarithmic strength
of the untempered momentum scale. -/
theorem cold_quarter {s : ℝ} (p : 0 < s) (h : s ≤ 1/4) :
    14.4/32 + 0.14 ≤ 14.4 / (32 * cold s) := by
  have a : Real.log s ≤ -1.386 := by
    have b := Real.log_le_log p (h.trans_eq (show (1:ℝ)/4 = ((2:ℝ)^2)⁻¹ by norm_num))
    rw [Real.log_inv,Real.log_pow] at b
    push_cast at b
    linarith only [b,Real.log_two_gt_d9]
  have l := (cold_range (show s ∈ Icc (0:ℝ) 1 from ⟨p.le, by linarith⟩)).1
  have z : cold s ≤ ((1+1.386/30:ℝ)⁻¹)^6 := by
    rw [cold_low h]
    apply pow_le_pow_left₀ (by exact le_of_lt (inv_pos.mpr (by linarith only [a])))
    exact inv_anti₀ (by norm_num) (by linarith only [a])
  rw [le_div_iff₀ (by positivity)]
  linarith only [z]

include d

/-- A pointwise bound uniform in the stress and in each charge scale. -/
theorem quarter (y : Space) (m : fraction (w/Λ) (outsideRegion v) y ≤ 1/4) :
    0.14 * fraction (w/Λ) (outsideRegion v) y ≤ excess J x (w/Λ) (D (w/Λ)) y := by
  let s := fraction (w/Λ) (outsideRegion v) y
  let P := pressure J (w/Λ) (D (w/Λ)) y
  have h : s ∈ Icc (0:ℝ) 1 := Mollifier.range (div_pos d.width d.length) _ _
  rcases h.1.eq_or_lt with j|j
  · change 0.14*s ≤ _
    rw [← j,mul_zero]
    exact excess_nonneg d y
  obtain ⟨p,l⟩ := cold_range h
  have a : 14.4*s ≤ P := trace_floor d y
  have b : 0 ≤ P := (mul_nonneg (by norm_num : (0:ℝ) ≤ 14.4) h.1).trans a
  have z : P / (32 * cold s) ≤ number J x (w/Λ) (D (w/Λ)) y :=
    (Width.number_squeeze x (cold_range h) b).1
  have k := (le_div_iff₀ (by positivity : 0 < 32 * cold s)).mp (cold_quarter j m)
  change 0.14*s ≤ number J x (w/Λ) (D (w/Λ)) y - P/32
  apply le_trans _ (sub_le_sub z (le_refl (P/32)))
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_right k h.1]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
