/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTestStep

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

variable {f : Space → ℝ} {K : Set Space} {L : ℝ}

theorem axis_limit (c : ContDiff ℝ 2 f) (i : Fin 3) (k : IsCompact K)
    (p : 0 < L) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ ν ∈ Icc 0 L,
      |axis (curve f i x) ν h - ν * deriv (deriv (curve f i x)) 0| ≤ ε := by
  have u := (k.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).uniformContinuousOn_of_continuous
    (joint_second c i).continuousOn
  obtain ⟨δ,d,j⟩ := uniformContinuousOn_iff.mp u (ε/L) (by positivity)
  have l : Tendsto (fun h : ℝ => √(6*L*h)) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (b.const_mul (6*L)).sqrt
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (lt_min zero_lt_one d))]
    with h ph lh
  intro x hx ν n
  change 0 < h at ph
  have pn := n.1
  have a : √(6*ν*h) < min 1 δ := lt_of_le_of_lt
    (Real.sqrt_le_sqrt (by gcongr; exact n.2)) lh
  obtain ⟨s,t,b,e,r⟩ := pair (smooth c i x) pn ph
  have z : angularStep ν h ^ 2 / (6*h) = ν := by
    rw [angularStep,min_eq_right (a.le.trans (min_le_left _ _)),sq_sqrt (by positivity)]
    field_simp
  let D := deriv (deriv (curve f i x))
  have near (y : ℝ) (hy : |y| ≤ angularStep ν h) : |D y-D 0| ≤ ε/L := by
    have m := (hy.trans (min_le_right _ _)).trans_lt a
    have w := j (x,y) ⟨hx,abs_le.mp (m.le.trans (min_le_left _ _))⟩
      (x,0) ⟨hx,by norm_num⟩ (by
        simpa [Prod.dist_eq,Real.dist_eq] using m.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at w
    exact w.le
  rw [r,z,← mul_sub,abs_mul,abs_of_nonneg pn]
  refine (mul_le_mul n.2 ?_ (abs_nonneg _) p.le).trans (mul_div_cancel₀ ε p.ne').le
  change |(D s + D t)/2-D 0| ≤ _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (near s b)).1,(abs_le.mp (near s b)).2,
    (abs_le.mp (near t e)).1,(abs_le.mp (near t e)).2]

theorem uniform (c : ContDiff ℝ 2 f) (k : IsCompact K) (p : 0 < L)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ ν ∈ Icc 0 L,
      |operator f x ν h - ν * lap f x| ≤ ε := by
  filter_upwards [eventually_all.mpr (fun i => axis_limit c i k p
    (show 0 < ε/3 by positivity))] with h a
  intro x hx ν n
  rw [axes,lap,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => a i x hx ν n)).trans ?_)
  simp
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
