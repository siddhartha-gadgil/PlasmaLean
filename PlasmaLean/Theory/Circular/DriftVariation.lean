/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.WellSmooth
public import PlasmaLean.Theory.Circular.ActionPulse

/-! # First drift variation by averaging over one bounce phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Set Real Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem drift_average {K : ℝ × ℝ → E}
    (c : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ Icc 0 (2*π), ContinuousAt K (u,t)) :
    ContinuousAt (fun t => ∫ u in 0..2*π, K (u,t)) 0 := by
  have h : 0 < 2*π := by positivity
  have ci (t : ℝ) (ct : ∀ u ∈ Icc 0 (2*π), ContinuousAt K (u,t)) :
      IntervalIntegrable (fun u => K (u,t)) MeasureTheory.volume 0 (2*π) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.le]
    intro u hu
    exact ((ct u hu).comp (f := fun s => (s,t)) (by fun_prop)).continuousWithinAt
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro δ hd
  let r := δ / (2*π) / 2
  have hr : 0 < r := by unfold r; positivity
  have b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ Icc 0 (2*π), ‖K (u,t) - K (u,0)‖ < r := by
    apply moving_interval (l := fun _ => 0) (r := fun _ => 2*π)
      (P := fun p => ‖K p - K (p.1,0)‖ < r) h continuousAt_const continuousAt_const
    intro u hu
    have C := c.self_of_nhds u hu
    exact (C.sub (C.comp (f := fun p : ℝ × ℝ => (p.1,0)) (by fun_prop))).norm.eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [b,c] with t ht ct
  rw [dist_eq_norm_sub,← intervalIntegral.integral_sub (ci t ct) (ci 0 c.self_of_nhds)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := r) ?_).trans_lt ?_
  · rw [uIoc_of_le h.le]
    exact fun u hu => (ht u (Ioc_subset_Icc_self hu)).le
  rw [sub_zero,abs_of_pos h]
  unfold r
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ h.ne']
  exact half_lt_self hd

/-- At zero drift every phase has the initial label. -/
theorem zero_drift {f : ℝ → E} (d : ∀ u ∈ Icc 0 (2*π), HasDerivAt f 0 u)
    {u : ℝ} (hu : u ∈ Icc 0 (2*π)) : f u = f 0 := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (f := f) (f' := fun _ => 0) (by
      rw [uIcc_of_le hu.1]
      exact fun t ht => d t ⟨ht.1, ht.2.trans hu.2⟩) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using eq.symm)

variable {a : ℝ} {H : ℝ × ℝ × ℝ × E → E} {f : ℝ × ℝ × E → ℝ → E}

/-- The first variation of the endpoint needs only continuity along the
solution family. At zero drift the integrand freezes at the launch label. -/
theorem drift_variation
    (sm : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n H (u,0,a,0))
    (cf : ContDiffAt ℝ 2 (fun p => f p (2*π)) (0,a,0))
    (sol : ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), f p 0 = p.2.2 ∧
      ∀ u ∈ Icc 0 (2*π), HasDerivAt (f p) (p.1 • H (u,p.1,p.2.1,f p u)) u)
    (joint : ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ u ∈ Icc 0 (2*π),
      ContinuousAt (Function.uncurry f) (p,u)) :
    ∀ᶠ x in 𝓝 (a,(0:E)), f (0,x) (2*π) = x.2 ∧
      fderiv ℝ (fun p => f p (2*π)) (0,x) (1,0) =
        ∫ u in 0..2*π, H (u,0,x) := by
  let K := fun q : ℝ × ℝ × ℝ × E => H (q.1,q.2.1,q.2.2.1,f q.2 q.1)
  have h : 0 < 2*π := by positivity
  have ck : ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ u ∈ Icc 0 (2*π), ContinuousAt K (u,p) := by
    have near : ∀ᶠ p in 𝓝 ((0:ℝ),a,(0:E)), ∀ u ∈ Icc 0 (2*π),
        ContDiffAt ℝ 1 H (u,p.1,p.2.1,f p u) := by
      apply moving_interval (l := fun _ => 0) (r := fun _ => 2*π)
        (P := fun q => ContDiffAt ℝ 1 H (q.1,q.2.1,q.2.2.1,f q.2 q.1))
        h continuousAt_const continuousAt_const
      intro u hu
      have d := sol.self_of_nhds
      have e : f (0,a,0) u = 0 :=
        (zero_drift (f := f (0,a,0)) (by simpa using d.2) hu).trans d.1
      have cc := (joint.self_of_nhds u hu).comp
        (f := fun q : ℝ × ℝ × ℝ × E => (q.2,q.1)) (x := (u,0,a,0)) (by fun_prop)
      have t : Tendsto (fun q : ℝ × ℝ × ℝ × E => (q.1,q.2.1,q.2.2.1,f q.2 q.1))
          (𝓝 (u,0,a,0)) (𝓝 (u,0,a,0)) := by
        have tf : ContinuousAt (fun q : ℝ × ℝ × ℝ × E => f q.2 q.1) (u,0,a,0) := cc
        simpa only [e] using (show ContinuousAt
          (fun q : ℝ × ℝ × ℝ × E => (q.1,q.2.1,q.2.2.1,f q.2 q.1)) (u,0,a,0)
          from continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (continuousAt_snd.snd.fst.prodMk tf))).tendsto
      exact t.eventually ((show ContDiffAt ℝ 1 H (u,0,a,0) by simpa using sm u hu 1).eventually
        (by norm_num))
    filter_upwards [near,joint] with p hp cp u hu
    have tf : ContinuousAt (fun q : ℝ × ℝ × ℝ × E => f q.2 q.1) (u,p) :=
      (cp u hu).comp (x := (u,p)) (f := fun q : ℝ × ℝ × ℝ × E => (q.2,q.1)) (by fun_prop)
    exact (hp u hu).continuousAt.comp
      (f := fun q : ℝ × ℝ × ℝ × E => (q.1,q.2.1,q.2.2.1,f q.2 q.1)) (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk (continuousAt_snd.snd.fst.prodMk tf)))
  have z : Tendsto (fun x : ℝ × E => ((0:ℝ),x)) (𝓝 (a,0)) (𝓝 (0,a,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [z.eventually (eventually_eventually_nhds.mpr (sol.and ck)),
    z.eventually (cf.eventually (by norm_num))] with x hx cx
  have s := hx.self_of_nhds.1
  have fr (u : ℝ) (hu : u ∈ Icc 0 (2*π)) : f (0,x) u = x.2 :=
    (zero_drift (f := f (0,x)) (by simpa using s.2) hu).trans s.1
  have base := fr _ (right_mem_Icc.mpr h.le)
  refine ⟨base,?_⟩
  have t : Tendsto (fun r : ℝ => (r,x)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have lim := drift_average (K := fun q => K (q.1,q.2,x)) (by
    filter_upwards [t.eventually hx] with r hr u hu
    exact (hr.2 u hu).comp (f := fun q : ℝ × ℝ => (q.1,q.2,x)) (x := (u,r)) (by fun_prop))
  have der := (cx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ x))
  apply der.unique
  rw [hasDerivAt_iff_tendsto_slope]
  have ei : (∫ u in 0..2*π, H (u,0,x)) = ∫ u in 0..2*π, K (u,0,x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.le]
    intro u hu
    simp [K,fr u hu]
  rw [ei]
  apply (lim.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(t.eventually hx).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hn
  have co : ContinuousOn (fun u => r • K (u,r,x)) (uIcc 0 (2*π)) := by
    rw [uIcc_of_le h.le]
    exact fun u hu => (continuousAt_const.smul ((hr.2 u hu).comp
      (f := fun v => (v,r,x)) (by fun_prop))).continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f (r,x))
    (by rw [uIcc_of_le h.le]; exact hr.1.2) co.intervalIntegrable
  rw [intervalIntegral.integral_smul,hr.1.1] at eq
  change (∫ u in 0..2*π, K (u,r,x)) = slope (fun e => f (e,x) (2*π)) 0 r
  rw [slope_def_module,sub_zero,base,← eq,inv_smul_smul₀ (show r ≠ 0 from hn)]

end PlasmaLean.Circular
