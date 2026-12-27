/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnLedgerGain

/-! # Recovering inventory bounds directly from scalar source equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Set MeasureTheory

private theorem propagate {S : ℝ} {f : ℝ → ℝ} (k : ℝ)
    (init : 0 ≤ f 0)
    (h : ∀ t ∈ Icc 0 S, ∃ d, HasDerivAt f d t ∧ 0 ≤ d+k*f t) :
    ∀ t ∈ Icc 0 S, 0 ≤ f t := by
  let g := fun t => Real.exp (k*t)*f t
  have m (t) (ht : t ∈ Icc 0 S) : ∃ d, HasDerivAt g d t ∧ 0 ≤ d := by
    obtain ⟨d,a,p⟩ := h t ht
    refine ⟨_,(((hasDerivAt_id' t).const_mul k).exp.mul a),?_⟩
    convert mul_nonneg (Real.exp_pos (k*t)).le p using 1
    ring
  have mono : MonotoneOn g (Icc 0 S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t ht => (m t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (m t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,a,p⟩ := m t (interior_subset ht)
      rwa [a.deriv]
  intro t ht
  have z : 0 ≤ g 0 := mul_nonneg (Real.exp_pos _).le init
  exact nonneg_of_mul_nonneg_right (z.trans (mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1))
    (Real.exp_pos _)

/-- Raw data use only launch values, the ODE, and pointwise reaction-rate bounds. -/
structure Source (x : ℝ → State) (S : ℝ) : Prop where
  duration : S ∈ Icc 0 10
  initial : (x 0).b = 0 ∧ (x 0).fast = 0 ∧ (x 0).lost = 0
  empty : (x 0).ash = 0 ∧ (x 0).WF = 0
  rates : ∀ t ∈ Icc 0 S, Rates x t
  rate : ∀ t ∈ Icc 0 S, 0.0029 < (x t).R ∧ (x t).R < 0.006775
  power : ∀ t ∈ Icc 0 S, 3500*(x t).R ≤ (x t).Y ∧ (x t).Y ≤ 3900*(x t).R
  cost : ∀ t ∈ Icc 0 S, 0 ≤ (x t).L ∧ (x t).L ≤ 191/400
  density : ∀ t ∈ Icc 0 S, 0.9 ≤ (x t).N ∧ (x t).N ≤ 1
  burn : IntervalIntegrable (fun t => (x t).R) volume 0 S
  charge : IntervalIntegrable (fun t => (x t).L) volume 0 S

namespace Source
variable {x : ℝ → State} {S : ℝ} (p : Source x S)
include p

theorem fast : ∀ t ∈ Icc 0 S, 0 ≤ (x t).fast ∧ (x t).fast ≤ 0.006775/4 := by
  have lo := propagate (f:=fun t => (x t).fast) (S:=S) 4 p.initial.2.1.ge
    (fun t ht => ⟨_,(p.rates t ht).fast,by unfold State.J; linarith [(p.rate t ht).1]⟩)
  have hi := propagate (f:=fun t => 0.006775/4-(x t).fast) (S:=S) 4
    (by simp only [p.initial.2.1]; norm_num)
    (fun t ht => ⟨_,(p.rates t ht).fast.const_sub _,by unfold State.J; linarith [(p.rate t ht).2]⟩)
  exact fun t ht => ⟨lo t ht,sub_nonneg.mp (hi t ht)⟩

theorem ash : ∀ t ∈ Icc 0 S, 0 ≤ (x t).ash ∧ (x t).ash ≤ 0.006775 := by
  have lo := propagate (f:=fun t => (x t).ash) (S:=S) 1 p.empty.1.ge
    (fun t ht => ⟨_,(p.rates t ht).ash,by unfold State.J; linarith [(p.fast t ht).1]⟩)
  have hi := propagate (f:=fun t => 0.006775-(x t).ash) (S:=S) 1
    (by simp only [p.empty.1]; norm_num)
    (fun t ht => ⟨_,(p.rates t ht).ash.const_sub _,by unfold State.J; linarith [(p.fast t ht).2]⟩)
  exact fun t ht => ⟨lo t ht,sub_nonneg.mp (hi t ht)⟩

theorem alpha : ∀ t ∈ Icc 0 S, 3500*(x t).fast ≤ (x t).WF ∧ (x t).WF ≤ 3900*(x t).fast := by
  have lo := propagate (f:=fun t => (x t).WF-3500*(x t).fast) (S:=S) 4
    (by simp [p.empty.2,p.initial.2.1])
    (fun t ht => ⟨_,(p.rates t ht).stock.sub ((p.rates t ht).fast.const_mul _),
      by unfold State.J; linarith [(p.power t ht).1]⟩)
  have hi := propagate (f:=fun t => 3900*(x t).fast-(x t).WF) (S:=S) 4
    (by simp [p.empty.2,p.initial.2.1])
    (fun t ht => ⟨_,((p.rates t ht).fast.const_mul _).sub (p.rates t ht).stock,
      by unfold State.J; linarith [(p.power t ht).2]⟩)
  exact fun t ht => ⟨sub_nonneg.mp (lo t ht),sub_nonneg.mp (hi t ht)⟩

theorem stock : ∀ t ∈ Icc 0 S, (x t).fast+(x t).ash ≤ (x t).b := by
  have h := propagate (f:=fun t => (x t).b-((x t).fast+(x t).ash)) (S:=S) 0
    (by simp [p.initial.1,p.initial.2.1,p.empty.1])
    (fun t ht => ⟨_,(p.rates t ht).burn.sub ((p.rates t ht).fast.add (p.rates t ht).ash),
      by linarith [(p.ash t ht).1]⟩)
  exact fun t ht => sub_nonneg.mp (h t ht)

theorem cumulative (t : ℝ) (ht : t ∈ Icc 0 S) :
    (x t).b < 0.06775 ∧ 0 ≤ (x t).lost ∧ (x t).lost ≤ 191/40 := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    rw [p.initial.1,p.initial.2.2]
    norm_num
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have sub' : Ioo 0 t ⊆ Icc 0 S := Ioo_subset_Icc_self.trans sub
  obtain ⟨r,hr,br⟩ := exists_hasDerivAt_eq_slope (fun v => (x v).b) (fun v => (x v).R) h
    (fun v hv => (p.rates v (sub hv)).burn.continuousAt.continuousWithinAt)
    (fun v hv => (p.rates v (sub' hv)).burn)
  obtain ⟨l,hl,bl⟩ := exists_hasDerivAt_eq_slope (fun v => (x v).lost) (fun v => (x v).L) h
    (fun v hv => (p.rates v (sub hv)).fuel.continuousAt.continuousWithinAt)
    (fun v hv => (p.rates v (sub' hv)).fuel)
  simp only [p.initial.1,p.initial.2.2,sub_zero] at br bl
  rw [← (eq_div_iff h.ne').mp br,← (eq_div_iff h.ne').mp bl]
  have tr := ht.2.trans p.duration.2
  exact ⟨by nlinarith [mul_lt_mul_of_pos_right (p.rate r (sub' hr)).2 h],
    mul_nonneg (p.cost l (sub' hl)).1 h.le,
    by nlinarith [mul_le_mul_of_nonneg_right (p.cost l (sub' hl)).2 h.le]⟩

theorem pulse : Pulse x S := by
  refine ⟨p.duration,p.initial,p.rates,?_,p.burn,p.charge⟩
  intro t ht
  obtain ⟨hb,hl⟩ := p.cumulative t ht
  exact ⟨hb,p.fast t ht,p.ash t ht,p.stock t ht,p.alpha t ht,hl,p.rate t ht,p.power t ht,
    ⟨(p.cost t ht).1,by linarith [(p.rate t ht).1,(p.cost t ht).2]⟩,p.density t ht⟩

end Source

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
