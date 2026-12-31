/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialFlux

/-! # An explicit cold edge contribution linear in relative smoothing width -/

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

variable {R : ℝ}

include d

theorem local_cost (m : 0 ≤ R)
    (h : ∀ y ∈ cthickening (w/Λ) (outsideRegion v), ‖y‖ ≤ R) (y : Space) :
    3 * (w/Λ) * fraction (w/Λ) (outsideRegion v) y ≤
      (w/Λ) * fieldDiv (probe (w/Λ) (outsideRegion v)) y +
      (24 * (w/Λ) + 3150 * R) * excess J x (w/Λ) (D (w/Λ)) y := by
  have p := div_pos d.width d.length
  have g := (v.v.dom.co.isBounded.subset subset_closure : Bornology.IsBounded (outsideRegion v))
  have o := (v.v.dom.oo.measurableSet : MeasurableSet (outsideRegion v))
  have k := Mollifier.range p (outsideRegion v) y
  have z := excess_nonneg d y
  have n : 0 ≤ (24 * (w/Λ) + 3150 * R) * excess J x (w/Λ) (D (w/Λ)) y := by positivity
  rw [probe_div p g]
  by_cases u : fraction (w/Λ) (outsideRegion v) y ≤ 1/4
  · have l := quarter d y u
    have b : fraction (w/Λ) (outsideRegion v) y * ‖y‖ ≤
        fraction (w/Λ) (outsideRegion v) y * R := by
      by_cases j : y ∈ cthickening (w/Λ) (outsideRegion v)
      · exact mul_le_mul_of_nonneg_left (h y j) k.1
      rw [fraction_zero p o j,zero_mul,zero_mul]
    have a := (mul_le_mul_of_nonneg_left (neg_le_abs _) p.le).trans (flux_bound p g y u)
    linarith only [a,b,mul_le_mul_of_nonneg_left l p.le,mul_le_mul_of_nonneg_left l m,
      mul_nonneg p.le z,mul_nonneg p.le (detect_nonneg k.1)]
  rw [detect_top (le_of_not_ge u),weight,max_eq_right (by linarith),mul_zero,zero_mul,zero_add]
  linarith only [mul_le_mul_of_nonneg_left k.2 p.le,n]

/-- Integrating the dilation test over all space bounds the edge cost
from below using only the nominal outer volume and an enclosing radius. -/
theorem edge_cost (m : 0 ≤ R)
    (h : ∀ y ∈ cthickening (w/Λ) (outsideRegion v), ‖y‖ ≤ R) :
    w/Λ * volume.real (outsideRegion v) / (8 * (w/Λ) + 1050 * R) ≤
      ∫ y, excess J x (w/Λ) (D (w/Λ)) y := by
  have p := div_pos d.width d.length
  have g := (v.v.dom.co.isBounded.subset subset_closure : Bornology.IsBounded (outsideRegion v))
  obtain ⟨i,f⟩ := fraction_integral p g.measure_lt_top
  obtain ⟨k,t⟩ := probe_budget p v.v.dom.oo.measurableSet g
  have a := integral_mono (i.const_mul (3 * (w/Λ))) ((k.const_mul (w/Λ)).add
    ((excess_int d).const_mul (24 * (w/Λ) + 3150 * R))) (local_cost d m h)
  simp only [Pi.add_apply] at a
  rw [integral_const_mul,integral_add (k.const_mul (w/Λ))
    ((excess_int d).const_mul (24 * (w/Λ) + 3150 * R)),integral_const_mul,
    integral_const_mul,f,t] at a
  rw [div_le_iff₀ (by positivity)]
  linarith only [a]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
