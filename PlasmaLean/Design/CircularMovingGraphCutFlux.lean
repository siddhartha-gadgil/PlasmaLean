/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutResolution

/-! # Smooth inner cutoffs with a uniform integral gradient bound -/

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
open scoped Convolution NNReal

private theorem mollify {K : ℝ≥0} {f : Space → ℝ} (h : LipschitzWith K f)
    (u : ∀ x, f x ∈ Icc (0:ℝ) 1) {d : ℝ} (pd : 0 < d) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, ‖fderiv ℝ g x‖ ≤ K) ∧
      ∀ x, (∀ y ∈ ball x d, f y = f x) → g x = f x := by
  let b : ContDiffBump (0 : Space) := ⟨d/2,d,half_pos pd,half_lt_self pd⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let g := b.normed volume ⋆[L,volume] f
  let w := b.normed volume
  have iw : Integrable w volume := b.integrable_normed
  have p (x) : 0 ≤ w x := b.nonneg_normed _
  have m : ∫ x, w x = 1 := b.integral_normed
  have e (x : Space) : g x = ∫ y, w y * f (x-y) := rfl
  have i (x : Space) : Integrable (fun y => w y * f (x-y)) volume := by
    refine iw.mono' (iw.aestronglyMeasurable.mul (h.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (p _) (u _).1)]
    exact mul_le_of_le_one_right (p _) (u _).2
  have lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,e,e,← integral_sub (i x) (i y)]
    refine le_trans (norm_integral_le_of_norm_le (iw.mul_const (K * dist x y)) ?_) ?_
    · filter_upwards with z
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (p _),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (by simpa using h.dist_le_mul (x-z) (y-z)) (p _)
    rw [integral_mul_const,m,one_mul]
  refine ⟨g,b.hasCompactSupport_normed.contDiff_convolution_left L
    b.contDiff_normed h.continuous.locallyIntegrable,?_,
    fun _ => norm_fderiv_le_of_lipschitzOn ℝ univ_mem lip.lipschitzOnWith,
    fun _ z => ContDiffBump.normed_convolution_eq_right z⟩
  intro x
  rw [e]
  exact ⟨integral_nonneg (fun y => mul_nonneg (p y) (u _).1),
    (integral_mono (i x) iw (fun y => mul_le_of_le_one_right (p y) (u _).2)).trans m.le⟩


variable {D : Set Space}

/-- The test vanishes in a neighbourhood of the complement. It equals
one away from the indicated layer and its derivative is supported there. -/
theorem inner_test (r : Regular D) {t : ℝ} (pt : 0 < t) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ 4/t) ∧
      ∀ x ∈ D, x ∉ thickening t (frontier D) → g =ᶠ[𝓝 x] fun _ => 1 := by
  let d := t/4
  have pd : 0 < d := by unfold d; positivity
  let u := fun x => infDist x Dᶜ
  have hu := lipschitz_infDist_pt Dᶜ
  let K : ℝ≥0 := ⟨4/t,by positivity⟩
  have h : LipschitzWith K (fun x => u x / d - 1) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos pd]
    have a : |u x-u y| ≤ dist x y := by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hu.dist_le_mul x y
    change _ ≤ 4/t * _
    rw [div_le_iff₀ pd]
    exact a.trans_eq (by unfold d; field_simp)
  let f := fun x => min (max (u x/d-1) 0) 1
  have lf : LipschitzWith K f := (h.max_const _).min_const _
  obtain ⟨g,c,b,bd,q⟩ := mollify lf (fun x =>
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩) (half_pos pd)
  have low (x : Space) (hx : u x < d/2) : g x = 0 := by
    have s (y) (hy : y ∈ ball x (d/2)) : f y = 0 := by
      have a : |u y-u x| ≤ dist y x := by
        simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hu.dist_le_mul y x
      have l : u y < d := by linarith [le_abs_self (u y-u x),mem_ball.mp hy]
      unfold f
      rw [max_eq_right (sub_nonpos.mpr ((div_lt_one pd).mpr l).le),min_eq_left zero_le_one]
    rw [q x (fun y hy => (s y hy).trans (s _ (mem_ball_self (half_pos pd))).symm),
      s _ (mem_ball_self (half_pos pd))]
  have sub : tsupport g ⊆ D := by
    have m : tsupport g ⊆ {x | d/2 ≤ u x} := by
      apply closure_minimal _ (isClosed_le continuous_const hu.continuous)
      intro x hx
      exact le_of_not_gt (fun j => hx (low _ j))
    intro x hx
    by_contra z
    exact (half_pos pd).not_ge ((show d/2 ≤ u x from m hx).trans
      (infDist_zero_of_mem (show x ∈ Dᶜ from z)).le)
  refine ⟨g,c,(r.bd.subset sub).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport g) subset_closure,sub,b,bd,?_⟩
  intro x hx far
  obtain ⟨y,hy,qy⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
    (fun e => r.bd.isCompact_closure.ne_univ (by rw [e,closure_univ]))
  have ge : t ≤ u x := le_of_not_gt (fun m =>
    far (mem_thickening_iff.mpr ⟨y,hy,qy ▸ (show infDist x Dᶜ < t from m)⟩))
  have lt : 3*d < u x := by unfold d; linarith
  filter_upwards [hu.continuous.continuousAt.eventually (lt_mem_nhds lt)] with z hz
  have s (y) (hy : y ∈ ball z (d/2)) : f y = 1 := by
    have a : |u z-u y| ≤ dist y z := by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm z y] using hu.dist_le_mul z y
    change 3*d < u z at hz
    have h : 2*d ≤ u y := by linarith [le_abs_self (u z-u y),mem_ball.mp hy]
    exact min_eq_right (le_max_of_le_left (by linarith [(le_div_iff₀ pd).mpr h]))
  exact (q z (fun y hy => (s y hy).trans (s _ (mem_ball_self (half_pos pd))).symm)).trans
    (s _ (mem_ball_self (half_pos pd)))


/-- The sharp-cut estimates are uniform as the transition thickness vanishes. -/
theorem cut_tests (r : Regular D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      (∫ x in D, ‖fderiv ℝ g x‖) ≤ 4*C ∧ (∫ x in D, |1-g x|) ≤ C*t := by
  obtain ⟨C,p,h⟩ := r.layer
  refine ⟨C,p,?_⟩
  intro t ht
  obtain ⟨g,c,k,s,b,d,q⟩ := inner_test r ht.1
  let V := thickening t (frontier D)
  have v : MeasurableSet V := isOpen_thickening.measurableSet
  have m := (h _ ht).trans_lt ENNReal.ofReal_lt_top
  have w : volume.real V ≤ C*t := by
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h _ ht)
    rwa [ENNReal.toReal_ofReal (mul_pos p ht.1).le] at e
  refine ⟨g,c,k,s,b,?_,?_⟩
  · have a := (c.continuous_fderiv (by simp)).norm
    have y := ((integrable_indicator_iff v).mpr (integrableOn_const (C := 4/t) m.ne))
    refine (integral_mono_ae ((a.continuousOn.integrableOn_compact
      r.bd.isCompact_closure).mono_set subset_closure) (y.mono_measure Measure.restrict_le_self) ?_).trans ?_
    · filter_upwards [ae_restrict_mem r.op.measurableSet] with x hx
      by_cases j : x ∈ V
      · rw [indicator_of_mem j]
        exact d x
      rw [indicator_of_notMem j,(q x hx j).fderiv_eq]
      simp
    have pt := ht.1
    refine (setIntegral_le_integral y (ae_of_all _ (fun _ =>
      indicator_nonneg (fun _ _ => by positivity) _))).trans ?_
    rw [integral_indicator v,setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 4/t)).trans_eq (by field_simp)
  have y := ((integrable_indicator_iff v).mpr (integrableOn_const (C := (1:ℝ)) m.ne))
  refine (integral_mono_ae (((continuous_const.sub c.continuous).abs.continuousOn.integrableOn_compact
    r.bd.isCompact_closure).mono_set subset_closure) (y.mono_measure Measure.restrict_le_self) ?_).trans ?_
  · filter_upwards [ae_restrict_mem r.op.measurableSet] with x hx
    simp only [Pi.sub_apply]
    by_cases j : x ∈ V
    · rw [indicator_of_mem j,abs_of_nonneg (sub_nonneg.mpr (b x).2)]
      exact sub_le_self _ (b x).1
    rw [indicator_of_notMem j,(q x hx j).self_of_nhds]
    simp
  refine (setIntegral_le_integral y (ae_of_all _ (fun _ =>
    indicator_nonneg (fun _ _ => by positivity) _))).trans ?_
  rwa [integral_indicator v,setIntegral_const,smul_eq_mul,mul_one]

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
