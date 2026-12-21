/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The first nonzero order and derivative scale of an analytic pressure seed -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology

theorem seed_order {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (zero : f 0 = 0) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, f t = 0) ∨
    ∃ (k : ℕ) (K c : ℝ), 0 < K ∧ 0 < c ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, |f t| ≤ K*t^(k+1)) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Ioc (h/2) h, 2*c*h^k ≤ |deriv f t| := by
  by_cases van : ∀ᶠ t : ℝ in 𝓝 0, f t = 0
  · exact Or.inl (van.filter_mono nhdsWithin_le_nhds)
  right
  obtain ⟨n,g,hg,gn,eq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr van
  simp only [sub_zero,smul_eq_mul] at eq
  cases n with
  | zero =>
    have e := eq.self_of_nhds
    simp [zero,Ne.symm gn] at e
  | succ k =>
    let D := fun t : ℝ => (k+1 : ℝ) * g t + t * deriv g t
    have dc : ContinuousAt D 0 :=
      (continuousAt_const.mul hg.continuousAt).add (continuousAt_id.mul hg.deriv.continuousAt)
    have pos : 0 < |D 0| := by
      simp only [D,zero_mul,add_zero,abs_pos]
      exact mul_ne_zero (by positivity) gn
    have d : ∀ᶠ t in 𝓝 (0:ℝ), deriv f t = t^k * D t := by
      have e : f =ᶠ[𝓝 0] fun t => t^(k+1) * g t := eq
      filter_upwards [e.deriv,hg.eventually_analyticAt] with t et gt
      rw [et]
      change deriv ((fun t => t^(k+1)) * g) t = _
      rw [((hasDerivAt_pow (k+1) t).mul gt.differentiableAt.hasDerivAt).deriv]
      simp only [D,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring
    refine ⟨k,|g 0|+1,|D 0|/(4*2^k),by positivity,by positivity,?_,?_⟩
    · have bound : ∀ᶠ t in 𝓝 (0:ℝ), |g t| < |g 0|+1 :=
        hg.continuousAt.abs.eventually (gt_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin,(eq.and bound).filter_mono nhdsWithin_le_nhds] with t ht h
      rw [h.1,abs_mul,abs_of_nonneg (pow_nonneg (le_of_lt (show 0 < t from ht)) _),mul_comm]
      exact mul_le_mul_of_nonneg_right h.2.le (pow_nonneg (le_of_lt (show 0 < t from ht)) _)
    · have bound : ∀ᶠ t in 𝓝 (0:ℝ), |D 0|/2 < |D t| :=
        dc.abs.eventually (lt_mem_nhds (half_lt_self pos))
      obtain ⟨r,hr,inc⟩ := (nhdsGT_basis_of_exists_gt (exists_gt (0:ℝ))).mem_iff.mp
        ((d.and bound).filter_mono nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
        with h hh hlt t ht
      have hp : 0 < h := hh
      have tp := (half_pos hp).trans ht.1
      obtain ⟨dt,bt⟩ := inc (show t ∈ Ioo (0:ℝ) r from ⟨tp,ht.2.trans_lt hlt⟩)
      rw [dt,abs_mul,abs_of_pos (pow_pos tp k)]
      calc
        _ = (h/2)^k * (|D 0|/2) := by rw [div_pow]; ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (half_pos hp).le ht.1.le k) bt.le
          (half_pos pos).le (pow_pos tp k).le

end PlasmaLean.Circular.CoilControl
