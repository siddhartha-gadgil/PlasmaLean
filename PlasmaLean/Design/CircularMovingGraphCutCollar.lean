/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutInterpolate
public import PlasmaLean.Design.CircularMovingGraphWallScaleBurn

/-! # Controlling the measuring collar by boundary area estimates -/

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
variable {D E : Set Space}

theorem half_buffer (d : Regular D) (p : 0 < volume.real D) :
    ∃ B, Regular B ∧ closure B ⊆ D ∧ volume.real D/2 < volume.real B := by
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity : 0 ≤ volume.real D/2)
    d.bd.measure_lt_top.ne).mpr (half_lt_self p)
  obtain ⟨K,sub,cp,lt⟩ := d.op.measurableSet.exists_lt_isCompact h
  obtain ⟨B,b,k,u⟩ := buffered cp d.op sub
  refine ⟨B,b,u,?_⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) b.bd.measure_lt_top.ne).mp
    (lt.trans_le (measure_mono k))

theorem outer_bound (d : Regular D) (p : 0 < volume.real D) :
    ∃ c : ℝ, 0 < c ∧ ∀ η ∈ Ioc (0:ℝ) 1, ∃ B, Regular B ∧
      cthickening (c*η) D ⊆ B ∧ closure B ⊆ thickening (2*c*η) D ∧
      volume.real B ≤ volume.real D * (1+η) := by
  obtain ⟨C,pc,h⟩ := d.layer
  let c := min (1/2:ℝ) (volume.real D/(2*C))
  have a : 0 < c := by unfold c; positivity
  have b : 2*c ≤ 1 := by linarith [show c ≤ 1/2 from min_le_left _ _]
  have w : C*(2*c) ≤ volume.real D := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2*C)).mp (show c ≤ _ from min_le_right _ _)]
  refine ⟨c,a,?_⟩
  intro η hη
  have pe := hη.1
  have t : 2*c*η ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,(mul_le_of_le_one_left pe.le b).trans hη.2⟩
  obtain ⟨B,r,m,s⟩ := buffered (isCompact_of_isClosed_isBounded isClosed_cthickening d.bd.cthickening)
    isOpen_thickening (cthickening_subset_thickening' (by positivity : 0 < 2*c*η)
      (by nlinarith : c*η < 2*c*η) D)
  refine ⟨B,r,m,s,?_⟩
  have ne : Dᶜ ≠ univ := by
    intro e
    have z : D = ∅ := by simpa using congrArg (fun S : Set Space => Sᶜ) e
    simp [z] at p
  have sub : B \ D ⊆ thickening (2*c*η) (frontier D) := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := exists_mem_frontier_infDist_compl_eq_dist (show x ∈ Dᶜ from hx.2) ne
    rw [frontier_compl] at hy
    rw [compl_compl] at eq
    obtain ⟨z,hz,q⟩ := mem_thickening_iff.mp (s (subset_closure hx.1))
    exact mem_thickening_iff.mpr ⟨y,hy,eq ▸ (infDist_le_dist_of_mem hz).trans_lt q⟩
  have k := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans (h _ t))
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(2*c*η))] at k
  have y : D ⊆ B := (self_subset_cthickening _).trans m
  change volume.real (B \ D) ≤ _ at k
  rw [measureReal_sdiff y d.op.measurableSet r.bd.measure_lt_top.ne] at k
  linarith [mul_le_mul_of_nonneg_right w pe.le]


/-- The outer set has the exact prescribed volume. Its collar is uniformly
comparable to the prescribed relative volume increment. -/
theorem collar (d : Regular D) (p : 0 < volume.real D) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ η ∈ Ioc (0:ℝ) 1, ∃ E, Regular E ∧
      cthickening (c*η) D ⊆ E ∧ closure E ⊆ thickening (C*η) D ∧
      volume.real E = volume.real D * (1+η) := by
  obtain ⟨c,pc,z⟩ := outer_bound d p
  obtain ⟨R,hR⟩ := d.bd.subset_ball 0
  let C := max (2*c) R + 1
  have cc : 2*c < C := (le_max_left _ _).trans_lt (lt_add_one _)
  refine ⟨c,C,pc,by linarith,?_⟩
  intro η hη
  have pe := hη.1
  obtain ⟨B,b,m,s,w⟩ := z η hη
  let f : Space → Space := fun x => (1+η) • x
  have a : 0 < (1+η) := by positivity
  have sub : closure B ∪ closure (f '' D) ⊆ thickening (C*η) D := by
    refine union_subset (s.trans (thickening_mono (by gcongr) _)) ?_
    have h : f '' D ⊆ thickening (max (2*c) R*η) D := by
      rintro _ ⟨x,hx,rfl⟩
      refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
      have u := (mem_ball.mp (hR hx)).trans_le (le_max_right (2*c) R)
      rw [dist_zero_right] at u
      rw [dist_eq_norm,show f x-x = η • x by simp [f,add_smul],norm_smul,
        Real.norm_of_nonneg pe.le,mul_comm]
      exact mul_lt_mul_of_pos_right u pe
    refine (closure_minimal (h.trans (thickening_subset_cthickening _ _))
      isClosed_cthickening).trans ?_
    exact cthickening_subset_thickening' (mul_pos (by linarith) pe)
      (mul_lt_mul_of_pos_right (lt_add_one _) pe) _
  obtain ⟨J,j,k,l⟩ := buffered (b.bd.isCompact_closure.union
    ((d.bd.isCompact_closure.image (by unfold f; fun_prop : Continuous f)).of_isClosed_subset
      isClosed_closure (closure_minimal (image_mono subset_closure)
        (d.bd.isCompact_closure.image (by unfold f; fun_prop : Continuous f)).isClosed)))
    isOpen_thickening sub
  have bj : B ⊆ J := subset_closure.trans (subset_union_left.trans k)
  have uj : f '' D ⊆ J := subset_closure.trans (subset_union_right.trans k)
  have h := measureReal_mono (μ := volume) uj j.bd.measure_lt_top.ne
  change volume.real ((fun x => (1+η) • x) '' D) ≤ _ at h
  rw [scaled_region a,volume_scale a d.op.measurableSet] at h
  have hl : 1+η ≤ (1+η)^3 := by nlinarith [pow_nonneg pe.le 3]
  obtain ⟨E,q,e⟩ := sweep_exists b j bj
    ⟨w,(mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hl p.le).trans h)⟩
  exact ⟨E,q.regular b j,m.trans q.base,(closure_mono (q.top bj)).trans l,e⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
