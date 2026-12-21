/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.BoundedBounce

/-! # Change of speed and time for exact mirror bounces -/

public section
namespace PlasmaLean.Circular
open Set Real

theorem PeriodBound.scale {f w : ℝ → ℝ} {l r P c : ℝ} (h : PeriodBound f w l r P)
    (hc : 0 < c) : PeriodBound (fun t => c^2*f t) w l r (P/c) := by
  obtain ⟨T,τ,q,v,hτ,hT,le,pq,pv,ql,vl,qr,vr,pos,neg,eq⟩ := h
  let d := fun t => t*c
  have dt (t : ℝ) : HasDerivAt d c t := by
    simpa using (hasDerivAt_id' t).mul_const c
  refine ⟨T/c,τ/c,q ∘ d,fun t => c*v (d t),div_pos hτ hc,div_lt_div_of_pos_right hT hc,
    div_le_div_of_nonneg_right le hc.le,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    simp only [Function.comp_apply,d,add_mul,div_mul_cancel₀ _ hc.ne',pq _]
  · intro t
    simp only [d,add_mul,div_mul_cancel₀ _ hc.ne',pv _]
  · simp [d,ql]
  · simp [d,vl]
  · simp [d,div_mul_cancel₀ _ hc.ne',qr]
  · simp [d,div_mul_cancel₀ _ hc.ne',vr]
  · intro t ht
    exact mul_pos hc (pos _ ⟨mul_pos ht.1 hc,(lt_div_iff₀ hc).mp ht.2⟩)
  · intro t ht
    exact mul_neg_of_pos_of_neg hc (neg _ ⟨(div_lt_iff₀ hc).mp ht.1,(lt_div_iff₀ hc).mp ht.2⟩)
  intro t
  obtain ⟨mem,pw,energy,dq,dv⟩ := eq (d t)
  refine ⟨mem,pw,?_,?_,?_⟩
  · rw [Function.comp_apply,mul_pow,mul_div_assoc,energy]
  · simpa only [Function.comp_apply,smul_eq_mul,mul_div_assoc] using dq.scomp t (dt t)
  · rw [deriv_const_mul_field]
    simpa only [Function.comp_apply,smul_eq_mul,Function.comp_def,sq,mul_assoc,mul_div_assoc]
      using (dv.scomp t (dt t)).const_mul c

end PlasmaLean.Circular
