/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularArcBounds
public import Mathlib.Analysis.ODE.Gronwall

/-! # Continuous dependence of the first variation on its coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology

theorem linear_limit {ι : Type*} {l : Filter ι} {T : ℝ}
    {A J : ℝ → Plane →L[ℝ] Plane} {Ai Ji : ι → ℝ → Plane →L[ℝ] Plane}
    (pt : 0 ≤ T) (ca : ContinuousOn A (Icc (-T) T)) (j0 : J 0 = ContinuousLinearMap.id ℝ Plane)
    (dj : ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t)
    (fam : ∀ᶠ i in l, Ji i 0 = ContinuousLinearMap.id ℝ Plane ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (Ji i) ((Ai i t).comp (Ji i t)) t)
    (lim : TendstoUniformlyOn Ai A l (Icc (-T) T)) :
    Tendsto (fun i => Ji i T) l (𝓝 (J T)) := by
  have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr pt) le_rfl
  have cj : ContinuousOn J (Icc (-T) T) :=
    fun t ht => (dj t ht).continuousAt.continuousWithinAt
  obtain ⟨M,bm⟩ := isCompact_Icc.exists_bound_of_continuousOn ca
  obtain ⟨N,bn⟩ := isCompact_Icc.exists_bound_of_continuousOn cj
  rw [Metric.tendsto_nhds]
  intro ε pe
  have good : ∀ᶠ δ : ℝ in 𝓝[>] 0, gronwallBound 0 (1+M) (δ*N) T < ε := by
    have c : Continuous (fun δ : ℝ => gronwallBound 0 (1+M) (δ*N) T) :=
      (gronwallBound_continuous_ε 0 (1+M) T).comp (continuous_id.mul continuous_const)
    exact c.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (show gronwallBound 0 (1+M) (0*N) T < ε by
        rw [zero_mul,gronwallBound_ε0_δ0]; exact pe))
  obtain ⟨δ,small,pδ,le⟩ := (good.and ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < δ at pδ
  filter_upwards [fam,Metric.tendstoUniformlyOn_iff.mp lim δ pδ] with i h close
  let F := Ji i - J
  let G := fun t => (Ai i t).comp (Ji i t) - (A t).comp (J t)
  have df (t) (ht : t ∈ Icc 0 T) : HasDerivAt F (G t) t :=
    (h.2 t (sub ht)).sub (dj t (sub ht))
  have bd (t) (ht : t ∈ Ico 0 T) : ‖G t‖ ≤ (1+M)*‖F t‖ + δ*N := by
    have mem := sub (Ico_subset_Icc_self ht)
    have err : ‖Ai i t - A t‖ ≤ δ := by
      rw [← dist_eq_norm,dist_comm]
      exact (close t mem).le
    have b : ‖Ai i t‖ ≤ 1+M := (norm_le_norm_sub_add _ (A t)).trans
      (add_le_add (err.trans le.le) (bm t mem))
    have eq : G t = (Ai i t).comp (F t) + (Ai i t - A t).comp (J t) := by
      apply ContinuousLinearMap.ext
      intro v
      simp [G,F]
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul err (bn t mem) (norm_nonneg _) pδ.le)))
  have result := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := G) (a := 0) (b := T)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [F,h.1,j0] : ‖F 0‖ ≤ 0) bd T (right_mem_Icc.mpr pt)
  rw [sub_zero] at result
  rw [dist_eq_norm]
  exact result.trans_lt small

end PlasmaLean.Circular.Construction.Flow.Persist
