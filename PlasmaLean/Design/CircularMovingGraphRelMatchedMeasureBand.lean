/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureClosed
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardVolume

/-! # Area-order cost of the two propagated transition layers -/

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
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
def transitionZone (v : Device τ β) (w Λ : ℝ) :=
  thickening (w+13) (expand Λ (faces v))

theorem band_volume (v : Device τ β) :
    ∃ η A : ℝ, 0 < η ∧ 0 < A ∧ ∀ {r : ℝ}, r ∈ Ioc (0:ℝ) η →
      volume.real (thickening r (faces v)) ≤ A*r := by
  obtain ⟨δ,B,p,b,h⟩ := Inward.volume_bound (innerFace v)
  obtain ⟨ε,C,q,c,g⟩ := Inward.volume_bound (outerFace v)
  refine ⟨min δ ε,B+C,lt_min p q,add_pos b c,?_⟩
  intro r m
  have j := (LaunchStress.faces_compact v).isBounded.cthickening (δ:=r)
  refine (measureReal_mono (thickening_subset_cthickening _ _) j.measure_lt_top.ne).trans ?_
  rw [faces,cthickening_union,add_mul]
  exact (measureReal_union_le ..).trans (add_le_add
    (h r ⟨m.1,m.2.trans (min_le_left _ _)⟩)
    (g r ⟨m.1,m.2.trans (min_le_right _ _)⟩))

theorem propagated_volume (v : Device τ β) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop,
      volume.real (transitionZone v w Λ) ≤ A*(w+13)*Λ^2 := by
  obtain ⟨η,A,p,b,h⟩ := band_volume v
  refine ⟨A,b,?_⟩
  intro w pw
  filter_upwards [LaunchStress.shrink (w+13) p,eventually_gt_atTop (0:ℝ)] with Λ g pl
  rw [transitionZone,LaunchStress.expand_layer pl]
  refine (Dilation.volume_scale pl isOpen_thickening.measurableSet).le.trans ?_
  exact (mul_le_mul_of_nonneg_left (h ⟨by positivity,g⟩) (pow_nonneg pl.le 3)).trans_eq
    (by field_simp)

theorem pack_volume (p : 0 < Λ) {R : ℝ} (h : 0 ≤ R) :
    Stability.packing (closedBall (0:Space) (Λ*R)) =
      Stability.packing (closedBall (0:Space) R) * Λ^3 := by
  rw [Stability.packing,Stability.packing,Measure.addHaar_real_closedBall _ _ (mul_nonneg p.le h),
    Measure.addHaar_real_closedBall _ _ h,dimension]
  ring

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
