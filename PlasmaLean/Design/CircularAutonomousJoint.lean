/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Linarith

/-! # Joint continuity of an autonomous global flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.JointFlow

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {φ : ℝ → E → E}

/-- At every point a single continuous local solver works for all time translates. -/
private theorem solver (hf : ContDiff ℝ 1 f)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t) (z : E) :
    ∃ α : E × ℝ → E, ∃ U ∈ 𝓝 (z,(0:ℝ)), IsOpen U ∧ ContinuousOn α U ∧
      ∀ x t s, (φ t x, s-t) ∈ U → α (φ t x,s-t) = φ s x := by
  obtain ⟨ε,hε,a,r,L,K,hr,pl⟩ := IsPicardLindelof.of_contDiffAt_one (hf.contDiffAt (x := z))
  obtain ⟨α,sol,c⟩ :=
    (pl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have zt : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith, by linarith⟩
  have sub := Set.prod_mono (ball_subset_closedBall (x := z) (ε := (r:ℝ)))
    (Ioo_subset_Icc_self (a := 0-ε) (b := 0+ε))
  have op := (isOpen_ball (x := z) (ε := (r:ℝ))).prod
    (isOpen_Ioo (a := 0-ε) (b := 0+ε))
  refine ⟨α,_,op.mem_nhds ⟨mem_ball_self hr,zt⟩,op,c.mono sub,?_⟩
  intro x t s hs
  let u : ℝ → E := fun τ => α (φ t x, τ)
  let v : ℝ → E := fun τ => φ (τ+t) x
  have p := sol (φ t x) (sub hs).1
  have cu : ContinuousOn u (Icc (0-ε) (0+ε)) :=
    fun τ h => (p.2 τ h).continuousWithinAt
  have dv (τ : ℝ) : HasDerivAt v (f (v τ)) τ :=
    HasDerivAt.comp_add_const τ t (ode x (τ+t))
  have cv : ContinuousOn v (Icc (0-ε) (0+ε)) :=
    fun τ _ => (dv τ).continuousAt.continuousWithinAt
  have compact := (isCompact_Icc.image_of_continuousOn cu).union
    (isCompact_Icc.image_of_continuousOn cv)
  obtain ⟨k,lk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
    hf.locallyLipschitz.locallyLipschitzOn
  have eq := ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ =>
    u '' Icc (0-ε) (0+ε) ∪ v '' Icc (0-ε) (0+ε)) (fun _ _ => lk) zt cu
    (fun τ h => (p.2 τ (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
    (fun _ h => Or.inl (mem_image_of_mem u (Ioo_subset_Icc_self h))) cv
    (fun τ _ => dv τ) (fun _ h => Or.inr (mem_image_of_mem v (Ioo_subset_Icc_self h)))
    (by simpa [u,v] using p.1) (sub hs).2
  simpa only [u,v,sub_add_cancel] using eq


/-- The set of times with continuous dependence on the launch point is
locally constant. The reverse implication uses the same local solver backward. -/
theorem joint (hf : ContDiff ℝ 1 f) (start : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (fun u => φ u x) (f (φ t x)) t) :
    Continuous (fun p : ℝ × E => φ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  let S := {s | ContinuousAt (φ s) x}
  have step (a : ℝ) : ∀ᶠ b in 𝓝 a, b ∈ S ↔ a ∈ S := by
    obtain ⟨α,U,hU,op,c,eq⟩ := solver hf ode (φ a x)
    have propagate (i j : ℝ) (h : (φ i x,j-i) ∈ U) (hi : i ∈ S) : j ∈ S := by
      have p : ContinuousAt (fun y => (φ i y, j-i)) x :=
        (show ContinuousAt (φ i) x from hi).prodMk continuousAt_const
      apply ((c.continuousAt (op.mem_nhds h)).comp_of_eq p rfl).congr
      filter_upwards [p (op.mem_nhds h)] with y hy
      exact eq y i j hy
    have p : ContinuousAt (fun b => (φ b x,a-b)) a :=
      (ode x a).continuousAt.prodMk (continuousAt_const.sub continuousAt_id)
    have q : ContinuousAt (fun b => (φ a x,b-a)) a :=
      continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const)
    have hu : U ∈ 𝓝 (φ a x,a-a) := by simpa only [sub_self] using hU
    filter_upwards [p hu,q hu] with b hb ha
    exact ⟨propagate b a hb, propagate a b ha⟩
  have cl : IsClopen S := by
    constructor
    swap
    · rw [isOpen_iff_mem_nhds]
      intro a ha
      exact (step a).mono fun _ h => h.mpr ha
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro a ha
      exact (step a).mono fun _ h hb => ha (h.mp hb)
  have zero : 0 ∈ S := by
    change ContinuousAt (φ 0) x
    rw [show φ 0 = id from funext start]
    exact continuousAt_id
  have ct : ContinuousAt (φ t) x := show t ∈ S by rw [cl.eq_univ ⟨0,zero⟩]; trivial
  obtain ⟨α,U,hU,op,c,eq⟩ := solver hf ode (φ t x)
  have p : ContinuousAt (fun q : ℝ × E => (φ t q.2,q.1-t)) (t,x) :=
    (ct.comp (continuousAt_snd (p := (t,x)))).prodMk (continuousAt_fst.sub continuousAt_const)
  have hu : U ∈ 𝓝 (φ t x,t-t) := by simpa only [sub_self] using hU
  apply ((c.continuousAt hu).comp_of_eq p rfl).congr
  filter_upwards [p hu] with q hq
  exact eq q.2 t q.1 hq

end PlasmaLean.Circular.JointFlow
