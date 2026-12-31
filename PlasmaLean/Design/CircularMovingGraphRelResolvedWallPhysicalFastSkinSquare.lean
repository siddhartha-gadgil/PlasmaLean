/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinMarks

/-! # Volume estimate for a two-dimensional Lipschitz patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Forms Contract Design.RationalStellarator PolynomialField Vacuum Fields.QSRank
namespace WallPhysical.Fast.Skin
variable {τ β : ℝ}


open Flights
variable {K : ℝ≥0} {F : ℝ × ℝ → Space} {a : ℝ} {U : Set Space}

/-- The explicit cost for a single closed square chart. Points on the
chart boundary and repeated values cause no change to the estimate. -/
theorem square_bound (p : 0 < a) (lip : LipschitzOnWith K F (Icc 0 a ×ˢ Icc 0 a)) :
    ∀ t ∈ Ioc (0:ℝ) 1, volume (thickening t (F '' (Icc 0 a ×ˢ Icc 0 a))) ≤
      ENNReal.ofReal (((a+1)^2 * ((K:ℝ)+2)^3 * (Real.pi*4/3))*t) := by
  have pa : 0 < a := p
  let C := (a+1)^2 * ((K:ℝ)+2)^3 * (Real.pi*4/3)
  intro t ht
  have pt := ht.1
  obtain ⟨N,c,card,cov⟩ := layer_grid pa lip pt ht.2
  let r := t + ((K:ℝ)+1)*t
  have pos : 0 < r := by unfold r; positivity
  have s : thickening t ((F '' (Icc 0 a ×ˢ Icc 0 a))) ⊆ ⋃ j, ball (c j) r := by
    intro x hx
    obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov (hy))
    exact mem_iUnion.mpr ⟨j,mem_ball.mpr ((dist_triangle _ y _).trans_lt
      (add_lt_add dy (mem_ball.mp hj)))⟩
  apply (measure_mono s).trans
  apply (measure_iUnion_le _).trans
  simp only [EuclideanSpace.volume_ball_fin_three,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_pow pos.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ r^3),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((a+1)^2/t^2) * (r^3 * (Real.pi*4/3)) := by gcongr
    _ = C*t := by unfold C r; field_simp; ring

theorem square (p : 0 < a) (lip : LipschitzOnWith K F (Icc 0 a ×ˢ Icc 0 a)) :
    Linear (F '' (Icc 0 a ×ˢ Icc 0 a)) := of_layer ⟨_,by positivity,square_bound p lip⟩

theorem empty : Linear ∅ := by
  refine ⟨1,one_pos,1,one_pos,?_⟩
  intro r k
  simp [k.1.le]

theorem compact (h : IsCompact U) (chart : ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, Linear V) :
    Linear U :=
  h.induction_on empty (fun _ _ j p => p.mono j) (fun _ _ p q => p.union q) chart

end WallPhysical.Fast.Skin
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
