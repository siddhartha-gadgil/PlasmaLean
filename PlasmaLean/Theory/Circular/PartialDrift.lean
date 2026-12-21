/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.DriftFlow

/-! # Drift from an interior phase to the end of a cycle -/

public section
namespace PlasmaLean.Circular
open Filter Set Metric Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem shift_constant {v : ℝ → ℝ}
    (dv : ∀ t ∈ Icc 0 (2*π), HasDerivAt v 0 t) (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
    v t = v 0 := by
  apply (convex_Icc (0:ℝ) (2*π)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) _ _ ht (left_mem_Icc.mpr two_pi_pos.le)
  · exact fun s hs => (dv s hs).differentiableAt.differentiableWithinAt
  intro s hs
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc two_pi_pos _ hs)
    (dv s hs).differentiableAt,(dv s hs).hasFDerivAt.fderiv]
  ext
  simp

theorem partial_drift {a : ℝ} {H : ℝ × ℝ × ℝ × E → E}
    (sm : ∀ u ∈ Icc 0 (2*π), ∀ n : ℕ, ContDiffAt ℝ n H (u,0,a,0))
    {U : Set (ℝ × ℝ × E)} (hU : U ∈ 𝓝 ((0:ℝ),a,(0:E))) :
    ∀ᶠ y in 𝓝 (π,(0:ℝ),a,(0:E)), y.1 ∈ Ioo 0 (2*π) ∧ ∃ z : ℝ → E,
      z y.1 = y.2.2.2 ∧ ∀ u ∈ Icc y.1 (2*π), (y.2.1,y.2.2.1,z u) ∈ U ∧
        HasDerivAt z (y.2.1 • H (u,y.2.1,y.2.2.1,z u)) u := by
  let R := fun w : ℝ => (π-w)/(2*π)
  let P := fun q : ℝ × ℝ × ℝ × ℝ × E =>
    (π+q.2.2.2.1+R q.2.2.2.1*q.1,q.2.1,q.2.2.1,q.2.2.2.2)
  let G := fun q : ℝ × ℝ × ℝ × ℝ × E => ((0:ℝ),R q.2.2.2.1 • H (P q))
  have cg (t : ℝ) (ht : t ∈ Icc 0 (2*π)) (n : ℕ) :
      ContDiffAt ℝ n G (t,0,a,0) := by
    have e : R 0 = 1/2 := by unfold R; field_simp; ring
    have mem : π+R 0*t ∈ Icc 0 (2*π) := by
      rw [e]
      constructor <;> linarith [pi_pos,ht.1,ht.2]
    have c : ContDiffAt ℝ n H (P (t,0,a,0)) := by simpa [P] using sm _ mem n
    have cp : ContDiffAt ℝ n P (t,0,a,0) := by unfold P R; fun_prop
    have cr : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ × ℝ × E => R q.2.2.2.1) (t,0,a,0) := by
      unfold R
      fun_prop
    exact contDiffAt_const.prodMk (cr.smul (c.comp _ cp))
  obtain ⟨f,_,sol,small,_⟩ := drift_flow cg
  let x := (π,(0:ℝ),a,(0:E))
  let L := fun y : ℝ × ℝ × ℝ × E => (y.2.1,y.2.2.1,y.1-π,y.2.2.2)
  have tL : Tendsto L (𝓝 x) (𝓝 ((0:ℝ),a,(0:ℝ × E))) := by
    have c : Continuous L := by unfold L; fun_prop
    simpa [x,L,Prod.mk_zero_zero] using c.tendsto x
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp hU
  have t : Tendsto Prod.fst (𝓝 x) (𝓝 π) := continuousAt_fst
  filter_upwards [tL.eventually sol,tL.eventually (small _ (ball_mem_nhds _ hd)),
    t.eventually (Ioo_mem_nhds pi_pos (by linarith [pi_pos] : π < 2*π)),
    ball_mem_nhds x hd] with y hy bound hm near
  let r := R (y.1-π)
  have hr : 0 < r := div_pos (by linarith [hm.2]) two_pi_pos
  let q := fun u => (u-y.1)/r
  let z := fun u => (f (L y) (q u)).2
  refine ⟨hm,z,by simp [z,q,hy.1,L],?_⟩
  intro u hu
  have hq : q u ∈ Icc 0 (2*π) := by
    refine ⟨div_nonneg (sub_nonneg.mpr hu.1) hr.le,(div_le_iff₀ hr).mpr ?_⟩
    unfold r R
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
    linarith [hu.2]
  constructor
  · apply sub
    have b := bound _ hq
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,x] at near b ⊢
    exact ⟨near.2.1,near.2.2.1,b.2⟩
  have dc (s : ℝ) (hs : s ∈ Icc 0 (2*π)) :
      HasDerivAt (fun v => (f (L y) v).1) 0 s := by
    have d := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hy.2 s hs)
    simpa [G,Function.comp_def] using d
  have e := shift_constant dc _ hq
  rw [hy.1] at e
  have d := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt (q u) (hy.2 _ hq)
  have dq : HasDerivAt q (1/r) u := ((hasDerivAt_id' u).sub_const _).div_const _
  have dz := d.scomp u dq
  change HasDerivAt z ((1/r) • y.2.1 • R (f (L y) (q u)).1 • H
    (π+(f (L y) (q u)).1+R (f (L y) (q u)).1*q u,y.2.1,y.2.2.1,z u)) u at dz
  change (f (L y) (q u)).1 = y.1-π at e
  have eu : π+(y.1-π)+R (y.1-π)*q u = u := by
    unfold q
    rw [show R (y.1-π) = r from rfl,mul_div_cancel₀ _ hr.ne']
    ring
  rw [e,eu,smul_comm (1/r),smul_smul (1/r),show 1/r*R (y.1-π) = 1 from div_mul_cancel₀ _ hr.ne',
    one_smul] at dz
  exact dz

end PlasmaLean.Circular
