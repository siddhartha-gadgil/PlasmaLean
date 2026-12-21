/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.BoundedBounce

/-! # A full bounce passes through each compatible state -/

@[expose] public section
namespace PlasmaLean.Circular
open Set

def PeriodVisit (f w : ℝ → ℝ) (l r P t₀ v₀ : ℝ) : Prop :=
  ∃ (T τ : ℝ) (q v : ℝ → ℝ), 0 < τ ∧ τ < T ∧ T ≤ P ∧
    (∃ s ∈ Icc 0 T, q s = t₀ ∧ v s = v₀) ∧
    Function.Periodic q T ∧ Function.Periodic v T ∧
    q 0 = l ∧ v 0 = 0 ∧ q τ = r ∧ v τ = 0 ∧
    (∀ t ∈ Ioo 0 τ, 0 < v t) ∧ (∀ t ∈ Ioo τ T, v t < 0) ∧
    ∀ t, q t ∈ Icc l r ∧ 0 < w (q t) ∧ v t^2/2 = f (q t) ∧
      HasDerivAt q (v t / w (q t)) t ∧ HasDerivAt v (deriv f (q t)/w (q t)) t

theorem PeriodBound.visit {f w : ℝ → ℝ} {l r P t₀ v₀ : ℝ} (h : PeriodBound f w l r P)
    (ht : t₀ ∈ Icc l r) (he : v₀^2/2 = f t₀) : PeriodVisit f w l r P t₀ v₀ := by
  obtain ⟨T,τ,q,v,a,b,c,pq,pv,ql,vl,qr,vr,up,dn,orb⟩ := h
  refine ⟨T,τ,q,v,a,b,c,?_,pq,pv,ql,vl,qr,vr,up,dn,orb⟩
  have cq : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (orb t).2.2.2.1.continuousAt
  have e (s : ℝ) (hs : q s = t₀) : v s ^ 2 = v₀ ^ 2 := by
    have u := (orb s).2.2.1
    rw [hs] at u
    linarith
  rcases le_total 0 v₀ with pos | neg
  · obtain ⟨s,hs,hq⟩ := intermediate_value_Icc a.le cq.continuousOn
      (show t₀ ∈ Icc (q 0) (q τ) by rwa [ql,qr])
    have vv : 0 ≤ v s := by
      rcases hs.1.eq_or_lt with eq | lt
      · rw [← eq,vl]
      rcases hs.2.eq_or_lt with eq | lt'
      · rw [eq,vr]
      exact (up s ⟨lt,lt'⟩).le
    exact ⟨s,⟨hs.1,hs.2.trans b.le⟩,hq,(sq_eq_sq₀ vv pos).mp (e s hq)⟩
  · have qt : q T = l := by simpa using (pq 0).trans ql
    have vt : v T = 0 := by simpa using (pv 0).trans vl
    obtain ⟨s,hs,hq⟩ := intermediate_value_Icc' b.le cq.continuousOn
      (show t₀ ∈ Icc (q T) (q τ) by rwa [qt,qr])
    have vv : v s ≤ 0 := by
      rcases hs.1.eq_or_lt with eq | lt
      · rw [← eq,vr]
      rcases hs.2.eq_or_lt with eq | lt'
      · rw [eq,vt]
      exact (dn s ⟨lt,lt'⟩).le
    refine ⟨s,⟨a.le.trans hs.1,hs.2⟩,hq,neg_injective ?_⟩
    rw [← sq_eq_sq₀ (neg_nonneg.mpr vv) (neg_nonneg.mpr neg),neg_sq,neg_sq]
    exact e s hq

end PlasmaLean.Circular
