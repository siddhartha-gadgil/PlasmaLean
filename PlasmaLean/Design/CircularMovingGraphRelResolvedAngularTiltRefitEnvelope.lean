/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitRange

/-! # Uniform approximation of both extremal measured quartic ratios -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

/-- The endpoint data use the right limit at release and the value at
the end of the prefix. No order assumption on the observed data is used. -/
structure Ends (Y : ℝ → ℝ) (T R p q ρ : ℝ) : Prop extends Valid Y T where
  top : |upper Y T / R^2 - p| ≤ ρ
  bottom : |lower Y T / R^2 - q| ≤ ρ

variable {Y Φ : ℝ → ℝ} {T R p ρ : ℝ}

theorem endpoints (r : 0 < R) (j : ρ < p) (t : 0 < T)
    (f : Tendsto Φ (𝓝[>] 0) (𝓝 p))
    (m : AntitoneOn Φ (Ioi 0))
    (a : ∀ s > 0, Φ s ≤ p)
    (b : ∀ s ∈ Ioc (0:ℝ) T, 0 ≤ Y s)
    (e : ∀ s ∈ Ioc (0:ℝ) T, |Y s / (R^2*s^4) - Φ (R*s)| ≤ ρ) :
    Ends Y T R p (Φ (R*T)) ρ := by
  have z := pow_pos r 2
  have k (s : ℝ) (h : s ∈ Ioc (0:ℝ) T) :
      Φ (R*T) - ρ ≤ Y s / s^4 / R^2 ∧ Y s / s^4 / R^2 ≤ p + ρ := by
    have u := e s h
    rw [mul_comm (R^2), ← div_div, abs_le] at u
    have l := m (show R*s ∈ Ioi (0:ℝ) from mul_pos r h.1)
      (show R*T ∈ Ioi (0:ℝ) from mul_pos r t) (mul_le_mul_of_nonneg_left h.2 r.le)
    constructor <;> linarith only [l,a _ (mul_pos r h.1),u.1,u.2]
  have un : (ratios Y T).Nonempty := ⟨_, T, ⟨t,le_rfl⟩,rfl⟩
  have above : ∀ x ∈ ratios Y T, x ≤ (p + ρ)*R^2 := by
    rintro _ ⟨s,h,rfl⟩
    exact (div_le_iff₀ z).mp (k s h).2
  have bd : BddAbove (ratios Y T) := ⟨_,above⟩
  have nn : ∀ x ∈ ratios Y T, 0 ≤ x := by
    rintro _ ⟨s,h,rfl⟩
    exact div_nonneg (b _ h) (pow_nonneg h.1.le _)
  have top : p - ρ ≤ upper Y T / R^2 := by
    have tend : Tendsto (fun s : ℝ => R*s) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [mul_zero,id_eq] using ((tendsto_const_nhds (x := R)).mul
          (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos r hs
    apply le_of_tendsto ((f.comp tend).sub_const ρ)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds t)] with s hs h
    have i : s ∈ Ioc (0:ℝ) T := ⟨hs,le_of_lt h⟩
    have g : Y s / s^4 ≤ upper Y T := le_csSup bd ⟨s,i,rfl⟩
    have u := e s i
    rw [mul_comm (R^2), ← div_div, abs_le] at u
    change Φ (R*s) - ρ ≤ _
    linarith only [u.1, div_le_div_of_nonneg_right g z.le]
  have live := (div_pos_iff_of_pos_right z).mp ((sub_pos.mpr j).trans_le top)
  refine ⟨⟨t,bd,nn,live⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [top]
  · linarith only [show upper Y T / R^2 ≤ p + ρ from (div_le_iff₀ z).mpr (csSup_le un above)]
  · rw [le_sub_iff_add_le,add_comm,← sub_eq_add_neg]
    apply (le_div_iff₀ z).mpr
    apply le_csInf un
    rintro _ ⟨s,h,rfl⟩
    exact (le_div_iff₀ z).mp (k s h).1
  have i : lower Y T ≤ Y T / T^4 := csInf_le ⟨0,nn⟩ ⟨T,⟨t,le_rfl⟩,rfl⟩
  have h := e T ⟨t,le_rfl⟩
  rw [mul_comm (R^2),← div_div,abs_le] at h
  linarith only [h.2,div_le_div_of_nonneg_right i z.le]

variable {q : ℝ}

theorem Ends.center (e : Ends Y T R p q ρ) :
    |midpoint Y T / R^2 - (p+q)/2| ≤ ρ := by
  have i : midpoint Y T / R^2 = (upper Y T / R^2 + lower Y T / R^2)/2 := by
    unfold midpoint
    ring
  rw [i,abs_le]
  obtain ⟨a,b⟩ := abs_le.mp e.top
  obtain ⟨c,d⟩ := abs_le.mp e.bottom
  constructor <;> linarith

/-- The exact minimax value is stable under sup-norm error, with a denominator
depending only on the limiting profile and not on the smallest observed value. -/
theorem Ends.error (e : Ends Y T R p q ρ) (h : 0 < p+q) :
    |defect Y T - (p-q)/(p+q)| ≤ 2*ρ/(p+q) := by
  have g : defect Y T * ((upper Y T / R^2) + (lower Y T / R^2)) =
      upper Y T / R^2 - lower Y T / R^2 := by
    rw [← add_div,← sub_div,← mul_div_assoc,defect,div_mul_cancel₀ _ e.sum.ne']
  have i := e.band
  have u : 0 ≤ 1 - defect Y T := sub_nonneg.mpr i.2
  have l : 0 ≤ 1 + defect Y T := add_nonneg zero_le_one i.1
  obtain ⟨a,b⟩ := abs_le.mp e.top
  obtain ⟨c,d⟩ := abs_le.mp e.bottom
  rw [abs_le,← neg_div,le_sub_iff_add_le,sub_le_iff_le_add,← add_div,← add_div,
    div_le_iff₀ h,le_div_iff₀ h]
  constructor
  · linarith only [g, mul_le_mul_of_nonneg_left a u, mul_le_mul_of_nonneg_left d l]
  linarith only [g, mul_le_mul_of_nonneg_left b u, mul_le_mul_of_nonneg_left c l]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
