/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutScale

/-! # The preassigned unit grid for directed velocity measurements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts


open Metric GraphMetric.Dilation


def unitCube (i : Fin 3 → ℤ) : Set Space :=
  {x | ∀ j, (i j : ℝ) < x j ∧ x j < i j + 1}

private def chart : Space ≃ₜ (Fin 3 → ℝ) := PiLp.homeomorph 2 (fun _ => ℝ)
private def center (i : Fin 3 → ℤ) (j : Fin 3) : ℝ := i j + 1/2

theorem cube_diam (i : Fin 3 → ℤ) (x : Space) (hx : x ∈ unitCube i)
    (y : Space) (hy : y ∈ unitCube i) : dist x y ≤ 2 := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  calc
    _ ≤ ∑ _j : Fin 3, (1:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro j _
      apply pow_le_pow_left₀ dist_nonneg
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(hx j).1,(hx j).2,(hy j).1,(hy j).2]
    _ ≤ _ := by norm_num

private theorem cube_eq (i : Fin 3 → ℤ) :
    unitCube i = chart ⁻¹' ball (center i) (1/2) := by
  ext x
  rw [mem_preimage,mem_ball,dist_pi_lt_iff (by norm_num : (0:ℝ) < 1/2)]
  apply forall_congr'
  intro j
  rw [Real.dist_eq,abs_lt]
  change ((i j : ℝ) < x j ∧ x j < i j + 1) ↔
    -(1/2:ℝ) < x j - (i j + 1/2) ∧ x j - (i j + 1/2) < 1/2
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private theorem volume_box (i : Fin 3 → ℤ) {r : ℝ} (p : 0 ≤ r) :
    volume (chart ⁻¹' ball (center i) r) = ENNReal.ofReal ((2*r)^3) := by
  rcases p.eq_or_lt with rfl|h
  · simp
  have m : MeasurePreserving chart volume volume := PiLp.volume_preserving_ofLp _
  rw [m.measure_preimage measurableSet_ball.nullMeasurableSet,Real.volume_pi_ball _ h,
    Fintype.card_fin]

theorem cube_volume (i : Fin 3 → ℤ) : volume (unitCube i) = 1 := by
  rw [cube_eq,volume_box _ (by norm_num)]
  norm_num

private theorem cube_closure (i : Fin 3 → ℤ) :
    closure (unitCube i) = chart ⁻¹' closedBall (center i) (1/2) := by
  rw [cube_eq,← chart.preimage_closure,closure_ball _ (by norm_num : (1/2:ℝ) ≠ 0)]

private theorem cube_open (i : Fin 3 → ℤ) : IsOpen (unitCube i) := by
  rw [cube_eq]
  exact isOpen_ball.preimage chart.continuous

private theorem cube_bd (i : Fin 3 → ℤ) : Bornology.IsBounded (unitCube i) := by
  apply Bornology.IsBounded.subset _ (subset_closure (s := unitCube i))
  erw [cube_closure,← chart.symm.image_eq_preimage_symm]
  exact ((isCompact_closedBall _ _).image chart.symm.continuous).isBounded


theorem cube_regular (i : Fin 3 → ℤ) : Regular (unitCube i) := by
  refine ⟨cube_open i,cube_bd i,108,by norm_num,?_⟩
  intro t ht
  let a := max 0 (1/2-t)
  let b := 1/2+t
  have p := ht.1
  have q := ht.2
  have pa : 0 ≤ a := le_max_left _ _
  have pb : 0 < b := by unfold b; positivity
  have le : a ≤ b := max_le pb.le (by unfold b; linarith)
  have sub : thickening t (frontier (unitCube i)) ⊆
      (chart ⁻¹' ball (center i) b) \ (chart ⁻¹' ball (center i) a) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    rw [(cube_open i).frontier_eq,cube_closure,cube_eq] at hy
    have e : dist (chart y) (center i) = 1/2 :=
      le_antisymm (mem_closedBall.mp hy.1) (not_lt.mp hy.2)
    have u : dist (chart x) (chart y) < t :=
      (dist_pi_lt_iff p).mpr fun j => (PiLp.dist_apply_le x y j).trans_lt hxy
    exact ⟨mem_ball.mpr (by unfold b; linarith [dist_triangle (chart x) (chart y) (center i)]),
      not_lt.mpr (max_le dist_nonneg (by
        linarith [dist_triangle (chart y) (chart x) (center i),dist_comm (chart x) (chart y)]))⟩
  apply (measure_mono sub).trans
  rw [measure_sdiff (preimage_mono (ball_subset_ball le))
    (isOpen_ball.preimage chart.continuous).measurableSet.nullMeasurableSet
    (by rw [volume_box i pa]; exact ENNReal.ofReal_ne_top),volume_box i pb.le,
    volume_box i pa,← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : b-a ≤ 2*t := by unfold b; linarith [show 1/2-t ≤ a from le_max_right _ _]
  have k : b ≤ 3/2 := by unfold b; linarith
  have w := le.trans k
  calc
    _ = 8*(b-a)*(b^2+b*a+a^2) := by ring
    _ ≤ 8*(2*t)*((3/2)^2+(3/2)*(3/2)+(3/2)^2) := by gcongr
    _ = _ := by ring


private theorem cube_ae (i : Fin 3 → ℤ) :
    ∀ᵐ x ∂volume, x ∈ closure (unitCube i) → x ∈ unitCube i := by
  have m : MeasurePreserving chart volume volume := PiLp.volume_preserving_ofLp _
  have e : volume (closure (unitCube i)) = volume (unitCube i) := by
    rw [cube_closure,cube_eq,m.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      m.measure_preimage measurableSet_ball.nullMeasurableSet,
      Measure.addHaar_closedBall_eq_addHaar_ball]
  have a := ae_eq_of_subset_of_measure_ge subset_closure e.le
    (cube_open i).measurableSet.nullMeasurableSet (cube_bd i).isCompact_closure.measure_lt_top.ne
  exact a.mono fun _ hx => hx.mpr

theorem floor_ae : ∀ᵐ x : Space ∂volume, x ∈ unitCube (fun j => ⌊x j⌋) := by
  filter_upwards [ae_all_iff.mpr cube_ae] with x hx
  apply hx
  rw [cube_closure,mem_preimage,mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/2)]
  intro j
  rw [Real.dist_eq,abs_le]
  change -(1/2:ℝ) ≤ x j - ((⌊x j⌋:ℝ)+1/2) ∧ x j - ((⌊x j⌋:ℝ)+1/2) ≤ 1/2
  constructor <;> linarith [Int.floor_le (x j),Int.lt_floor_add_one (x j)]

theorem cube_floor {i : Fin 3 → ℤ} {x : Space} (h : x ∈ unitCube i) :
    (fun j => ⌊x j⌋) = i :=
  funext fun j => Int.floor_eq_iff.mpr ⟨(h j).1.le,(h j).2⟩

structure Grid (E W : Set Space) (k : Finset (Fin 3 → ℤ)) : Prop where
  regular : ∀ i ∈ k, Regular (unitCube i)
  inside : ∀ i ∈ k, unitCube i ⊆ W
  diam : ∀ i ∈ k, ∀ x ∈ unitCube i, ∀ y ∈ unitCube i, dist x y ≤ 2
  disjoint : (k : Set (Fin 3 → ℤ)).PairwiseDisjoint unitCube
  cover : ∀ᵐ x ∂volume.restrict E, ∃ i ∈ k, x ∈ unitCube i

theorem grid {E W : Set Space} (bd : Bornology.IsBounded E) (sub : thickening 3 E ⊆ W) :
    ∃ k, Grid E W k := by
  classical
  obtain ⟨R,hR⟩ := bd.subset_ball 0
  let k := (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc ⌊-R⌋ ⌊R⌋)).filter
    (fun i => (unitCube i ∩ E).Nonempty)
  refine ⟨k,fun i _ => cube_regular i,?_,fun i _ => cube_diam i,?_,?_⟩
  · intro i hi x hx
    obtain ⟨y,hy,ey⟩ := (Finset.mem_filter.mp hi).2
    exact sub (mem_thickening_iff.mpr ⟨y,ey,(cube_diam i x hx y hy).trans_lt (by norm_num)⟩)
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne ((cube_floor hi).symm.trans (cube_floor hj))
  filter_upwards [ae_restrict_of_ae floor_ae,(ae_restrict_mem
    (show MeasurableSet (closure E) from isClosed_closure.measurableSet)).filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl))]
    with x hx he
  refine ⟨_,Finset.mem_filter.mpr ⟨?_,?_⟩,hx⟩
  · apply Fintype.mem_piFinset.mpr
    have w := mem_closedBall.mp (closure_minimal (hR.trans ball_subset_closedBall)
      isClosed_closedBall he)
    have b (j) : |x j| ≤ R := by
      have e := PiLp.dist_apply_le x 0 j
      simpa using e.trans w
    exact fun j => Finset.mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp (b j)).1,Int.floor_mono (abs_le.mp (b j)).2⟩
  exact mem_closure_iff.mp he _ (cube_open _) hx

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
