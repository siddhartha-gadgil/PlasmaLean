/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityColor

/-! # Fine scaled cubes with a location-independent tube constant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts GraphMetric.Dilation
open Bath.Burn.Retain
namespace Balancing


abbrev Index := Fin 3 → ℤ
def box (r : ℝ) (i : Index) := Dilation.back r ⁻¹' unitCube i

private def chart : Space ≃ₜ (Fin 3 → ℝ) := PiLp.homeomorph 2 (fun _ => ℝ)
private def center (r : ℝ) (i : Index) (j : Fin 3) : ℝ := r*(i j + 1/2)

variable {r : ℝ}

private theorem box_eq (pr : 0 < r) (i : Index) :
    box r i = chart ⁻¹' ball (center r i) (r/2) := by
  ext x
  rw [mem_preimage,mem_ball,dist_pi_lt_iff (half_pos pr)]
  apply forall_congr'
  intro j
  rw [Real.dist_eq,abs_lt]
  change ((i j : ℝ) < r⁻¹*x j ∧ r⁻¹*x j < i j + 1) ↔
    -(r/2) < x j - r*(i j + 1/2) ∧ x j - r*(i j + 1/2) < r/2
  rw [lt_inv_mul_iff₀ pr,inv_mul_lt_iff₀ pr]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private theorem volume_box (x : Fin 3 → ℝ) {r : ℝ} (p : 0 ≤ r) :
    volume (chart ⁻¹' ball x r) = ENNReal.ofReal ((2*r)^3) := by
  rcases p.eq_or_lt with rfl|h
  · simp
  have m : MeasurePreserving chart volume volume := PiLp.volume_preserving_ofLp _
  rw [m.measure_preimage measurableSet_ball.nullMeasurableSet,Real.volume_pi_ball _ h,
    Fintype.card_fin]

theorem box_volume (pr : 0 < r) (i : Index) : volume.real (box r i) = r^3 := by
  rw [Measure.real,box_eq pr,volume_box _ (half_pos pr).le,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.toReal_ofReal (pow_pos pr 3).le]

theorem box_regular (hr : r ∈ Ioc (0:ℝ) 1) (i : Index) :
    Regular (box r i) ∧ Tube (box r i) 108 := by
  have pr := hr.1
  have qr := hr.2
  have cl : closure (box r i) = chart ⁻¹' closedBall (center r i) (r/2) := by
    rw [box_eq pr,← chart.preimage_closure,closure_ball _ (half_pos pr).ne']
  have op : IsOpen (box r i) := (cube_regular i).op.preimage (by unfold Dilation.back; fun_prop)
  have bd : Bornology.IsBounded (box r i) := by
    apply Bornology.IsBounded.subset _ (subset_closure (s := box r i))
    erw [cl,← chart.symm.image_eq_preimage_symm]
    exact ((isCompact_closedBall _ _).image chart.symm.continuous).isBounded
  suffices h : Tube (box r i) 108 from ⟨⟨op,bd,108,by norm_num,h.layer⟩,h⟩
  refine ⟨by norm_num,?_⟩
  intro t ht
  let a := max 0 (r/2-t)
  let b := r/2+t
  have p := ht.1
  have q := ht.2
  have pa : 0 ≤ a := le_max_left _ _
  have pb : 0 < b := by unfold b; positivity
  have le : a ≤ b := max_le pb.le (by unfold b; linarith)
  have sub : thickening t (frontier (box r i)) ⊆
      (chart ⁻¹' ball (center r i) b) \ (chart ⁻¹' ball (center r i) a) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    rw [op.frontier_eq,cl,box_eq pr] at hy
    have e : dist (chart y) (center r i) = r/2 :=
      le_antisymm (mem_closedBall.mp hy.1) (not_lt.mp hy.2)
    have u : dist (chart x) (chart y) < t :=
      (dist_pi_lt_iff p).mpr fun j => (PiLp.dist_apply_le x y j).trans_lt hxy
    exact ⟨mem_ball.mpr (by unfold b; linarith [dist_triangle (chart x) (chart y) (center r i)]),
      not_lt.mpr (max_le dist_nonneg (by
        linarith [dist_triangle (chart y) (chart x) (center r i),dist_comm (chart x) (chart y)]))⟩
  apply (measure_mono sub).trans
  rw [measure_sdiff (preimage_mono (ball_subset_ball le))
    (isOpen_ball.preimage chart.continuous).measurableSet.nullMeasurableSet
    (by rw [volume_box (center r i) pa]; exact ENNReal.ofReal_ne_top),volume_box (center r i) pb.le,
    volume_box (center r i) pa,← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : b-a ≤ 2*t := by unfold b; linarith [show r/2-t ≤ a from le_max_right _ _]
  have k : b ≤ 3/2 := by unfold b; linarith
  have w := le.trans k
  calc
    _ = 8*(b-a)*(b^2+b*a+a^2) := by ring
    _ ≤ 8*(2*t)*((3/2)^2+(3/2)*(3/2)+(3/2)^2) := by gcongr
    _ = _ := by ring



end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
