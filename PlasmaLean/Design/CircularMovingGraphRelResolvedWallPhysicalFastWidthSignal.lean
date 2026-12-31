/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthSheet

/-! # A reference-current signal in the uncooled part of every thin sheet -/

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

/-- Each sufficiently thin layer has a point with unscaled momentum profile
and current of order 1/r. This bound uses only the two-sided rolling ball
condition, the sheet jump at one point and the averaging kernel. -/
theorem signal (u : Traces v) {p : Space} (hp : p ∈ frontier (outsideRegion v))
    {A : ℝ} (pa : 0 < A) (jp : A < ‖u.weight p‖) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∃ x ∈ closedBall p r,
      1/2 < fraction r (outsideRegion v) x ∧
      A/4 ≤ r * ‖sheetCurrent r (sheets v) u.weight x‖ := by
  let E := u.weight p
  have pn : 0 < ‖E‖ := pa.trans jp
  have f : ‖E‖*A < ⟪E,u.weight p⟫ := by
    change ‖E‖*A < ⟪E,E⟫
    rw [real_inner_self_eq_norm_sq,sq]
    exact mul_lt_mul_of_pos_left jp pn
  have c : ContinuousAt (fun y => ⟪E,u.weight y⟫) p :=
    continuousAt_const.inner (Onset.Sensor.weight_continuous u hp)
  obtain ⟨δ,d,t⟩ := Metric.mem_nhds_iff.mp (c.preimage_mem_nhds (lt_mem_nhds f))
  obtain ⟨R,k⟩ := u.last.rolling
  have a := k.positive
  refine ⟨min R (δ/2),by positivity,?_⟩
  intro r hr
  obtain ⟨pr,j⟩ := hr
  obtain ⟨i,l⟩ := le_min_iff.mp j
  obtain ⟨x,m,n,q⟩ := warm_gradient k hp pr i
  have b (y : Space) (hy : y ∈ ball x r) : ‖E‖ * A ≤ ⟪E,u.weight y⟫ := by
    have v : dist y p < δ :=
      (dist_triangle y x p).trans_lt (by linarith only [mem_ball.mp hy,mem_closedBall.mp m,l])
    exact le_of_lt (show ‖E‖ * A < ⟪E,u.weight y⟫ from t (mem_ball.mpr v))
  have z := (mul_le_mul_of_nonneg_left (gradient_le u pr x) (mul_pos pn pa).le).trans
    ((projection u pr x E b).trans (real_inner_le_norm _ _))
  rw [mul_assoc] at z
  have f := le_of_mul_le_mul_left z pn
  refine ⟨x,m,n,?_⟩
  linarith only [mul_le_mul_of_nonneg_left q pa.le,mul_le_mul_of_nonneg_left f pr.le]

theorem warm_sheet (u : Traces v) :
    ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∃ x,
      1/2 < fraction r (outsideRegion v) x ∧
      A ≤ r * ‖sheetCurrent r (sheets v) u.weight x‖ := by
  obtain ⟨p,_,s⟩ := Onset.Tritium.radial_point v
  have t := norm_pos_iff.mpr (s.tangent u).2
  obtain ⟨δ,d,f⟩ := signal u s.atEdge (half_pos t) (half_lt_self t)
  refine ⟨_,div_pos (half_pos t) (by norm_num : (0:ℝ) < 4),δ,d,?_⟩
  intro r k
  obtain ⟨x,_,j⟩ := f r k
  exact ⟨x,j⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
