/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeKernel

/-! # Weak differentiation of cone averages -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift

open Set Fields Filter Topology Metric MeasureTheory
open CoilControl.Newtonian Forms Fields.QSRank

namespace Cone

variable {b f : Space → ℝ} {r : ℝ} {U : Set Space}

def average (U : Set Space) (f b : Space → ℝ) (y : Space) (r : ℝ) :=
  ∫ x in U, scaled b y r x * f x

private def rate (b : Space → ℝ) (y : Space) (t : ℝ) (x : Space) :=
  -(∑ i, fderiv ℝ (scaled (axis b i) y t) x (unitAxis i))

private theorem rate_cont (cb : ContDiff ℝ 2 b) (y : Space) :
    ContinuousOn (fun p : ℝ × Space => rate b y p.1 p.2) (Ioi 0 ×ˢ univ) := by
  let z := fun p : ℝ × Space => p.1⁻¹ • (p.2-y)
  have t : ContinuousOn (fun p : ℝ × Space => p.1⁻¹) (Ioi 0 ×ˢ univ) :=
    continuousOn_fst.inv₀ fun p hp => (show 0 < p.1 from hp.1).ne'
  have cz : ContinuousOn z (Ioi 0 ×ˢ univ) :=
    t.smul (continuousOn_snd.sub continuousOn_const)
  have dc := (cb.continuous_fderiv (by norm_num)).comp_continuousOn cz
  unfold rate
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  have ci : ContinuousOn (fun p : ℝ × Space => z p i) (Ioi 0 ×ˢ univ) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp_continuousOn cz
  simp_rw [axis_deriv cb]
  exact (t.pow 4).mul ((cb.continuous.comp_continuousOn cz).add
    (ci.mul (dc.clm_apply continuousOn_const)))

set_option maxHeartbeats 600000 in
private theorem integral_rate {K : Set Space} (cp : IsCompact K) (inc : U ⊆ K)
    (mf : MemLp f 2 (volume.restrict U)) (cb : ContDiff ℝ 2 b)
    (y : Space) (pr : 0 < r) :
    HasDerivAt (average U f b y) (∫ x in U, rate b y r x * f x) r := by
  let I := Icc (r/2) (r+1)
  have pi : I ⊆ Ioi (0:ℝ) := fun _ h => (half_pos pr).trans_le h.1
  obtain ⟨C,bd⟩ := (isCompact_Icc.prod cp).exists_bound_of_continuousOn
    (s := I ×ˢ K) ((rate_cont cb y).mono (prod_mono pi (subset_univ _)))
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using (measure_mono inc).trans_lt (cp.measure_lt_top (μ := volume))⟩
  have g := mf.integrable (by norm_num)
  have a (t : ℝ) := (scaled_reg cb y t).continuous
  have c : Continuous (rate b y r) :=
    by
      unfold rate
      apply Continuous.neg
      apply continuous_finsetSum
      intro i _
      exact ((scaled_reg (axis_reg cb i) y r).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have im : IntegrableOn (fun x => scaled b y r x * f x) U := by
    obtain ⟨M,bm⟩ := cp.exists_bound_of_continuousOn (a r).continuousOn
    apply (g.norm.const_mul M).mono' ((a r).aestronglyMeasurable.mul g.aestronglyMeasurable)
    filter_upwards [ae_mono (Measure.restrict_mono_set volume inc)
      (ae_restrict_mem cp.measurableSet)] with x hx
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (bm _ hx) (norm_nonneg _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => scaled b y t x * f x) (F' := fun t x => rate b y t x * f x)
    (s := I) (Icc_mem_nhds (half_lt_self pr) (lt_add_one _))
    (Eventually.of_forall fun t => (a t).aestronglyMeasurable.mul g.aestronglyMeasurable)
    im (c.aestronglyMeasurable.mul g.aestronglyMeasurable) ?_ (g.norm.const_mul C)
    (Eventually.of_forall fun x t ht => (scale_deriv cb y x (pi ht)).mul_const (f x))).2
  filter_upwards [ae_mono (Measure.restrict_mono_set volume inc)
    (ae_restrict_mem cp.measurableSet)] with x hx t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (bd (t,x) ⟨ht,hx⟩) (norm_nonneg _)


/-- Weak differentiation of an inward average only uses test functions
supported on the given side. -/
theorem average_deriv {K : Set Space} (cp : IsCompact K) (inc : U ⊆ K)
    (mf : MemLp f 2 (volume.restrict U)) {u : Fin 3 → Space → ℝ}
    (d : ∀ i, WeakD U f (u i) (unitAxis i))
    (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b)
    (y : Space) (pr : 0 < r) (sub : ∀ z ∈ tsupport b, y + r • z ∈ U) :
    HasDerivAt (average U f b y) (∑ i, average U (u i) (axis b i) y r) r := by
  have k (i) := scaled_compact (kb.of_isClosed_subset (isClosed_tsupport _) (axis_sub b i)) y pr
  have c (i) := scaled_reg (axis_reg cb i) y r
  have s (i) : tsupport (scaled (axis b i) y r) ⊆ U :=
    (scaled_sub _ y pr).trans (image_subset_iff.mpr fun z hz => sub z (axis_sub b i hz))
  have m : WindowL2 U f := fun L _ => mf.mono_measure
    (Measure.restrict_mono_set _ inter_subset_left)
  have a := integral_rate cp inc mf cb y pr
  simp only [rate,neg_mul,Finset.sum_mul,integral_neg] at a
  rw [integral_finsetSum _ (fun i _ => m.test_deriv (c i) (k i) (unitAxis i)),
    ← Finset.sum_neg_distrib] at a
  simp_rw [d _ _ (c _) (k _) (s _),neg_neg] at a
  exact a

end Cone
end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
