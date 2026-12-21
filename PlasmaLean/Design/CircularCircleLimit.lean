/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularConjugacy
public import PlasmaLean.Theory.Circular.DegreeOne

/-! # Passing to the limit in the translated circle equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Real Filter Topology CircleEquation

def CircleSolutionWith (P : (ℝ → ℝ) → (ℝ → ℝ) → Prop) (τ s r : ℝ) (E : Plane → Plane) : Prop :=
  ∃ (H : ℝ ≃ₜ ℝ) (V : ℝ → ℝ) (c : ℝ), P H V ∧ Continuous V ∧
    (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic V (2*π) ∧
    (∀ t, |V t| ≤ 1) ∧ ∀ t,
      let x := (H t,r + V t)
      (H (t + shift τ s r) - (t + shift τ s r)) - (H t - t) =
        s^2 * (τ * V t + (E x).1) ∧
      V (t + shift τ s r) - V t = s^2 * ((E x).2 - c)

private theorem limit_periodic {U : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (cu : ∀ n, Continuous (U n)) (pu : ∀ n, Function.Periodic (U n) (2*π))
    (sa : Summable a) (diff : ∀ n t, |U (n+1) t - U n t| ≤ a n) :
    ∃ u : ℝ → ℝ, Continuous u ∧ Function.Periodic u (2*π) ∧
      TendstoUniformly U u atTop ∧ ∀ t, Tendsto (fun n => U n t) atTop (𝓝 (u t)) := by
  have bound (t : ℝ) (n : ℕ) : dist (U n t) (U n.succ t) ≤ a n := by
    rw [dist_comm,Real.dist_eq]
    exact diff n t
  have ex (t : ℝ) : ∃ l, Tendsto (fun n => U n t) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable a (bound t) sa)
  choose u hu using ex
  have un : TendstoUniformly U u atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    filter_upwards [(tendsto_sum_nat_add a).eventually (gt_mem_nhds he)] with n hn t
    rw [dist_comm]
    apply (dist_le_tsum_of_dist_le_of_tendsto a (bound t) sa (hu t) n).trans_lt
    simpa only [add_comm n] using hn
  refine ⟨u,un.continuous (Eventually.of_forall cu).frequently,?_,un,hu⟩
  intro t
  exact tendsto_nhds_unique (hu (t+2*π)) ((hu t).congr' (Eventually.of_forall
    fun n => (pu n t).symm))

/-- Summable uniform increments and vanishing pointwise residuals yield
a translated invariant circle. The half-Lipschitz bound on the angular
correction keeps the limiting degree-one lift strictly increasing. -/
theorem circle_limit_with {P : (ℝ → ℝ) → (ℝ → ℝ) → Prop} {τ s r : ℝ} {E : Plane → Plane} {U V : ℕ → ℝ → ℝ} {c a : ℕ → ℝ}
    (hr : r ∈ Icc 2 4) (ce : ∀ x : Plane, x.2 ∈ Icc 1 5 → ContinuousAt E x)
    (cu : ∀ n, Continuous (U n)) (cv : ∀ n, Continuous (V n))
    (pu : ∀ n, Function.Periodic (U n) (2*π)) (pv : ∀ n, Function.Periodic (V n) (2*π))
    (bv : ∀ n t, |V n t| ≤ 1) (lu : ∀ n t u, |U n t - U n u| ≤ |t-u|/2)
    (sa : Summable a) (diff : ∀ n t, |U (n+1) t-U n t| ≤ a n ∧
      |V (n+1) t-V n t| ≤ a n ∧ |c (n+1)-c n| ≤ a n)
    (res : ∀ t, Tendsto (fun n => U n (t+shift τ s r) - U n t -
      s^2*(τ * V n t + (E (t+U n t,r+V n t)).1)) atTop (𝓝 0) ∧
      Tendsto (fun n => V n (t+shift τ s r) - V n t -
        s^2*((E (t+U n t,r+V n t)).2 - c n)) atTop (𝓝 0))
    (preserve : ∀ u v, TendstoUniformly U u atTop → TendstoUniformly V v atTop →
      P (fun t => t+u t) v) :
    CircleSolutionWith P τ s r E := by
  obtain ⟨u,uc,up,un,hu⟩ := limit_periodic cu pu sa (fun n t => (diff n t).1)
  obtain ⟨v,vc,vp,vn,hv⟩ := limit_periodic cv pv sa (fun n t => (diff n t).2.1)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
    (f := c) a (fun n => by rw [dist_comm,Real.dist_eq]; exact (diff n 0).2.2) sa)
  have vb (t : ℝ) : |v t| ≤ 1 :=
    le_of_tendsto (hv t).abs (Eventually.of_forall fun n => bv n t)
  let h := fun t => t + u t
  have per (t : ℝ) : h (t+2*π) = h t + 2*π := by
    unfold h
    rw [up t]
    ring
  have mono : StrictMono h := by
    intro t w htw
    have le : |u t-u w| ≤ |t-w|/2 := le_of_tendsto ((hu t).sub (hu w)).abs
      (Eventually.of_forall fun n => lu n t w)
    rw [abs_of_neg (sub_neg.mpr htw)] at le
    unfold h
    linarith [(abs_le.mp le).2]
  have onto := degree_one (by positivity : 0 < 2*π) (continuous_id.add uc) per
  let H := (mono.orderIsoOfSurjective h onto).toHomeomorph
  refine ⟨H,v,b,preserve u v un vn,vc,per,vp,vb,?_⟩
  intro t
  have mem : r + v t ∈ Icc 1 5 := by
    constructor <;> linarith [hr.1,hr.2,(abs_le.mp (vb t)).1,(abs_le.mp (vb t)).2]
  have he := (ce (t+u t,r+v t) mem).tendsto.comp
    (((hu t).const_add t).prodMk_nhds ((hv t).const_add r))
  have one := tendsto_nhds_unique (((hu (t+shift τ s r)).sub (hu t)).sub
    ((((hv t).const_mul τ).add he.fst_nhds).const_mul (s^2))) (res t).1
  have two := tendsto_nhds_unique (((hv (t+shift τ s r)).sub (hv t)).sub
    ((he.snd_nhds.sub hb).const_mul (s^2))) (res t).2
  refine ⟨?_,sub_eq_zero.mp two⟩
  change (h (t + shift τ s r) - (t + shift τ s r)) - (h t - t) =
    s^2 * (τ * v t + (E (h t,r+v t)).1)
  simpa only [h,add_sub_cancel_left] using sub_eq_zero.mp one

theorem circle_limit {τ s r : ℝ} {E : Plane → Plane} {U V : ℕ → ℝ → ℝ} {c a : ℕ → ℝ}
    (hr : r ∈ Icc 2 4) (ce : ∀ x : Plane, x.2 ∈ Icc 1 5 → ContinuousAt E x)
    (cu : ∀ n, Continuous (U n)) (cv : ∀ n, Continuous (V n))
    (pu : ∀ n, Function.Periodic (U n) (2*π)) (pv : ∀ n, Function.Periodic (V n) (2*π))
    (bv : ∀ n t, |V n t| ≤ 1) (lu : ∀ n t u, |U n t - U n u| ≤ |t-u|/2)
    (sa : Summable a) (diff : ∀ n t, |U (n+1) t-U n t| ≤ a n ∧
      |V (n+1) t-V n t| ≤ a n ∧ |c (n+1)-c n| ≤ a n)
    (res : ∀ t, Tendsto (fun n => U n (t+shift τ s r) - U n t -
      s^2*(τ * V n t + (E (t+U n t,r+V n t)).1)) atTop (𝓝 0) ∧
      Tendsto (fun n => V n (t+shift τ s r) - V n t -
        s^2*((E (t+U n t,r+V n t)).2 - c n)) atTop (𝓝 0)) :
    CircleSolution τ s r E := by
  obtain ⟨H,v,b,_,vc,per,vp,vb,eq⟩ :=
    circle_limit_with (P := fun _ _ => True) hr ce cu cv pu pv bv lu sa diff res
      (fun _ _ _ _ => trivial)
  exact ⟨H,v,b,vc,per,vp,vb,eq⟩

end PlasmaLean.Circular.Construction.Flow
