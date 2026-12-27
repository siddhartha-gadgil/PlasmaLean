/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutWall

/-! # Resolution and launch clearance on a common family of dilations -/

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


open Metric
variable {A O B W E : Set Space} {U : ℝ → Set Space} {L c C : ℝ}

def resolution (L : ℝ) := L ^ (-(1/4) : ℝ)

def annulus (U : ℝ → Set Space) (L r : ℝ) :=
  U (min 1 (r+resolution L)) \ U (max 0 (r-resolution L))

theorem annulus_volume (n : Nested A O E B U) (h : 1 ≤ L)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    resolution L * volume.real E ≤ volume.real (annulus U L r) := by
  have a : 0 < resolution L := Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _
  have b : resolution L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have z : resolution L ≤ min 1 (r+resolution L) - max 0 (r-resolution L) := by
    rw [le_sub_iff_add_le,add_max,le_min_iff]
    constructor <;> apply max_le <;> linarith [hr.1,hr.2]
  rw [annulus,n.band (le_max_left _ _) (by linarith) (min_le_left _ _)]
  exact mul_le_mul_of_nonneg_right z n.geometry.pos.le

theorem annulus_core (n : Nested A O E B U) (h : 0 ≤ resolution L)
    (s : resolution L ≤ n.geometry.θ/2)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) (n.geometry.θ/2)) : annulus U L r ⊆ A := by
  have x : min 1 (r+resolution L) ≤ n.geometry.θ := min_le_of_right_le (by linarith [hr.2])
  exact sdiff_subset.trans ((n.mono ⟨le_min zero_le_one (by linarith [hr.1]),min_le_left _ _⟩
    n.first_mem x).trans n.first.subset)

theorem annulus_empty_bound (n : Nested A O E B U)
    (h : 1 ≤ L) (v : volume.real E = volume.real O * (1+increment L))
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    volume.real (annulus U L r \ O) ≤ L ^ (-(1/12) : ℝ) * volume.real (annulus U L r) := by
  have pl := zero_lt_one.trans_le h
  have a : 0 < resolution L := Real.rpow_pos_of_pos pl _
  have i := n.inner.trans n.middle
  have y : volume.real O / volume.real E ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos i n.geometry.pos).le,((div_lt_one n.geometry.pos).mpr n.outer).le⟩
  have e := n.reg _ (right_mem_Icc.mpr zero_le_one)
  have m := n.reg _ y
  have sub := n.mono y (right_mem_Icc.mpr zero_le_one) y.2
  rw [n.last] at e
  rw [n.second] at m
  rw [n.last,n.second] at sub
  have j : annulus U L r ⊆ E :=
    sdiff_subset.trans ((n.mono ⟨le_min zero_le_one (by linarith [hr.1]),min_le_left _ _⟩
      (right_mem_Icc.mpr zero_le_one) (min_le_left _ _)).trans n.last.subset)
  refine (measureReal_mono (sdiff_subset_sdiff j Subset.rfl)
    (measure_ne_top_of_subset sdiff_subset e.bd.measure_lt_top.ne)).trans ?_
  rw [measureReal_sdiff sub m.op.measurableSet e.bd.measure_lt_top.ne]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (annulus_volume n h hr) (by positivity))
  rw [← mul_assoc,resolution,← Real.rpow_add pl,show -(1/12:ℝ) + -(1/4) = -(1/3) by norm_num]
  change _ ≤ increment L * _
  linarith [mul_le_mul_of_nonneg_left n.outer.le (increment_mem h).1.le]


theorem resolved (a : Regular A) (o : Regular O) (pa : 0 < volume.real A)
    (ma : volume.real A < volume.real O) (pc : 0 < c) (R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ E U, Observes A O W B c C L E U →
      thickening R (Dilation.back L ⁻¹' O) ⊆ E ∧
      (∀ r ∈ Icc (0:ℝ) ((volume.real (Dilation.back L ⁻¹' A) / volume.real E)/2),
        annulus U L r ⊆ Dilation.back L ⁻¹' A) ∧
      annulus U L 1 ⊆ E \ (Dilation.back L ⁻¹' A) ∧
      (∀ r ∈ Icc (0:ℝ) 1,
        resolution L * volume.real E ≤ volume.real (annulus U L r) ∧
        volume.real (annulus U L r \ (Dilation.back L ⁻¹' O)) ≤
          L ^ (-(1/12) : ℝ) * volume.real (annulus U L r)) := by
  have po := pa.trans ma
  have t : Tendsto resolution atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)
  have x : 0 < volume.real A / (4 * volume.real O) := by positivity
  have y : 0 < 1 - volume.real A / volume.real O := sub_pos.mpr ((div_lt_one po).mpr ma)
  filter_upwards [eventually_ge_atTop 1,t.eventually (gt_mem_nhds x),t.eventually (gt_mem_nhds y),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).eventually
      (eventually_ge_atTop (R/c))] with L h dx dy pow
  intro E U n
  have pl := zero_lt_one.trans_le h
  have p := (increment_mem h).1
  have pt : 0 < resolution L := Real.rpow_pos_of_pos pl _
  have eq : n.cuts.geometry.θ = volume.real A / (volume.real O * (1+increment L)) := by
    change volume.real (Dilation.back L ⁻¹' A) / volume.real E = _
    rw [n.volume_eq,Dilation.volume_scale pl o.op.measurableSet,Dilation.volume_scale pl a.op.measurableSet,
      mul_assoc,mul_div_mul_left _ _ (by positivity)]
  have low : resolution L ≤ n.cuts.geometry.θ/2 := by
    rw [eq,div_div]
    exact dx.le.trans (div_le_div_of_nonneg_left pa.le (by positivity)
      (by nlinarith [(increment_mem h).2]))
  have hi : n.cuts.geometry.θ ≤ 1-resolution L := by
    rw [eq]
    refine (div_le_div_of_nonneg_left pa.le po (by nlinarith)).trans (by linarith)
  exact ⟨(thickening_mono ((div_le_iff₀' pc).mp pow) _).trans n.lower,
    fun _ hr => annulus_core n.cuts pt.le low hr,n.cuts.edge le_rfl pt.le hi,
    fun _ hr => ⟨annulus_volume n.cuts h hr,annulus_empty_bound n.cuts h n.volume_eq hr⟩⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
