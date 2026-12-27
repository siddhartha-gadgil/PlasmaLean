/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewCompare
public import PlasmaLean.Design.CircularMovingGraphSkewResolvent
public import PlasmaLean.Design.CircularMovingGraphSkewFlow

/-! # Strong convergence on compact time intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew

open Real Set
open scoped RealInnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0) (B : X →L[ℝ] X)


open Filter Topology

variable [CompleteSpace X] (ε : ℕ → ℝ) (p : ∀ n, 0 < ε n) (lim : Tendsto ε atTop (𝓝 0))
  (A : ℕ → X →L[ℝ] X) (eq : ∀ n x, K (A n x) - ε n • A n x = x)
  (initial : ∀ n x, ‖A n (K x)‖ ≤ ‖x‖)

include sk p eq initial in
theorem regular_compare (x : X) {T : ℝ} :
    ∃ C : ℝ, ∀ n m t, t ∈ Icc 0 T →
      ‖path (A n) B (K x) t - path (A m) B (K x) t‖^2 ≤ C * ε n + C * ε m := by
  let M := Real.exp (‖B‖*T)*(‖x‖ + 2*‖B‖*‖K x‖)
  let c := 2*‖B‖
  let u (n : ℕ) := path (A n) B (K x)
  have bound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖A n (u n s)‖ ≤ M :=
    (path_regular_bound K sk (A n) B (p n) (eq n) (initial n) x hs.1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg B))) (by positivity))
  refine ⟨Real.exp (c*T)*2*M^2*T,?_⟩
  intro n m t ht
  let D := 2*((ε n + ε m)*M^2)
  have pc : 0 ≤ c := by unfold c; positivity
  have pd : 0 ≤ D := by unfold D; have := p n; have := p m; positivity
  have dt (s : ℝ) := ((path_deriv (A n) B (K x) s).sub
    (path_deriv (A m) B (K x) s)).norm_sq
  refine (estimate pc pd (by simp [path_zero]) dt ?_ ht.1).trans ?_
  · intro s hs
    have h := Icc_subset_Icc_right ht.2 hs
    have l := compare_point K sk B (p n) (p m) (eq n (u n s)) (eq m (u m s))
      (bound n s h) (bound m s h)
    simp only [c,D,u,Pi.sub_apply] at l ⊢
    linarith only [l]
  · refine (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 pc))
      (mul_le_mul_of_nonneg_left ht.2 pd) (mul_nonneg pd ht.1) (exp_pos _).le).trans_eq ?_
    unfold D
    ring


include sk p eq initial lim in
theorem path_cauchy (inj : Function.Injective K) (x : X) {T : ℝ} :
    UniformCauchySeqOn (fun n => path (A n) B x) atTop (Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro r pr
  let F := Real.exp (‖B‖*T)
  have pf : 0 < F := exp_pos _
  obtain ⟨y,hy⟩ := (dense_range K sk inj).exists_dist_lt x
    (show 0 < r/3/F by positivity)
  rw [dist_eq_norm,lt_div_iff₀ pf,mul_comm] at hy
  have near (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (path (A n) B x t) (path (A n) B (K y) t) < r/3 := by
    rw [dist_eq_norm]
    exact (path_sub_bound K sk (A n) B (p n) (eq n) x (K y) ht.1).trans_lt
      ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg B))) (norm_nonneg _)).trans_lt hy)
  obtain ⟨C,b⟩ := regular_compare K sk B ε p A eq initial y (T := T)
  have z : Tendsto (fun n => C * ε n) atTop (𝓝 0) := by simpa using lim.const_mul C
  obtain ⟨N,h⟩ := eventually_atTop.1 (z.eventually
    (gt_mem_nhds (show 0 < (r/3)^2/2 by positivity)))
  refine ⟨N,?_⟩
  intro n hn m hm t ht
  have w : dist (path (A n) B (K y) t) (path (A m) B (K y) t) < r/3 := by
    rw [dist_eq_norm]
    have a : C * ε n < (r/3)^2/2 := h n hn
    have d : C * ε m < (r/3)^2/2 := h m hm
    nlinarith [b n m t ht]
  have q := near m t ht
  rw [dist_comm] at q
  refine lt_of_le_of_lt (dist_triangle _ (path (A n) B (K y) t) _) ?_
  linarith only [near n t ht,q,w,dist_triangle (path (A n) B (K y) t)
    (path (A m) B (K y) t) (path (A m) B x t)]


include sk p eq initial lim in
theorem path_limit (inj : Function.Injective K) (x : X) :
    ∃ w : ℝ → X, ∀ T : ℝ, 0 < T →
      TendstoUniformlyOn (fun n => path (A n) B x) w atTop (Icc 0 T) := by
  let u := fun n => path (A n) B x
  have c (T : ℝ) : UniformCauchySeqOn u atTop (Icc 0 T) :=
    path_cauchy K sk B ε p lim A eq initial inj x
  have ex (t : ℝ) : ∃ y, 0 ≤ t → Tendsto (fun n => u n t) atTop (𝓝 y) := by
    by_cases h : 0 ≤ t
    · obtain ⟨y,b⟩ := cauchySeq_tendsto_of_complete
        ((c t).cauchySeq (right_mem_Icc.mpr h))
      exact ⟨y,fun _ => b⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose w h using ex
  exact ⟨w,fun T _ => (c T).tendstoUniformlyOn_of_tendsto fun t ht => h t ht.1⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
