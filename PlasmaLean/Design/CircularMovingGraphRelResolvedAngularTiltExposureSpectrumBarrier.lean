/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBarrier

/-! # An initial defect layer whose integrated cost is small -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Exposure.Spectrum
open Set

theorem interval_bound {v : ℝ → ℝ} {K C r t : ℝ}
    (k : 0 ≤ K) (c : 0 ≤ C) (s : 4*t*K ≤ 1) (p : r ∈ Icc (0:ℝ) t)
    (n : ∀ z, 0 ≤ v z) (a : ContinuousOn v (Icc 0 t))
    (d : ∀ z ∈ Ioo r t, ∃ w, HasDerivAt (fun x => v x^2) w z ∧
      w ≤ 2*v z*(C+K*v z)) :
    v t ≤ 2*v r+4*(t-r)*C := by
  have i : 4*(t-r)*K ≤ 1 := by linarith only [s,mul_nonneg p.1 k]
  have e : ContinuousOn (fun z => v (r+z)) (Icc 0 (t-r)) :=
    a.comp (continuous_const.add continuous_id).continuousOn
      (fun _ h => ⟨add_nonneg p.1 h.1,by change r+_ ≤ t; linarith only [h.2]⟩)
  have b : v (r + (t-r)) ≤ 2*v (r+0) + 4*(t-r)*C := by
    refine Angular.barrier k c i (sub_nonneg.mpr p.2) (fun _ => n _) e ?_
    intro z hz
    obtain ⟨w,h,j⟩ := d (r+z) ⟨lt_add_of_pos_right _ hz.1,by linarith only [hz.2]⟩
    refine ⟨w,?_,j⟩
    simpa only [mul_one,Function.comp_def] using
      (h.comp z ((hasDerivAt_id' z).const_add r))
  simpa only [add_sub_cancel,add_zero] using b

/-- At time t the running discrepancy has an extra error bounded by
8·r·A if the larger forcing is confined to the initial interval of length r. -/
theorem split_bound {v : ℝ → ℝ} {K C A r t : ℝ}
    (k : 0 ≤ K) (c : 0 ≤ C) (u : 0 ≤ A) (s : 4*t*K ≤ 1) (p : 0 ≤ t) (q : 0 ≤ r)
    (n : ∀ z, 0 ≤ v z) (a : ContinuousOn v (Icc 0 t))
    (h : ∀ z ∈ Ioo 0 t, ∃ w, HasDerivAt (fun x => v x^2) w z ∧
      w ≤ 2*v z*((C+A)+K*v z))
    (d : ∀ z ∈ Ioo r t, ∃ w, HasDerivAt (fun x => v x^2) w z ∧
      w ≤ 2*v z*(C+K*v z)) :
    v t ≤ 4*v 0 + 12*t*C + 8*r*A := by
  rcases le_total t r with l|l
  · have e := Angular.barrier k (add_nonneg c u) s p n a h
    linarith only [e,n 0,mul_nonneg p c,mul_nonneg p u,mul_le_mul_of_nonneg_right l u]
  have e := Angular.barrier k (add_nonneg c u)
    (show 4*r*K ≤ 1 by linarith only [s,mul_le_mul_of_nonneg_right l k]) q n
    (a.mono (Icc_subset_Icc_right l)) (fun z j => h z (Ioo_subset_Ioo_right l j))
  have f := interval_bound k c s ⟨q,l⟩ n a d
  linarith only [e,f,mul_nonneg p c,mul_le_mul_of_nonneg_right l c]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Exposure.Spectrum
