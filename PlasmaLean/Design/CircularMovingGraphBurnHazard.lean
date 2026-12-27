/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnThermalRate

/-! # Supporting exponentials for velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S s t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

private theorem support_exp {w b : ℝ → ℝ} (pos : ∀ r ∈ Icc 0 S, 0 < w r)
    (anti : AntitoneOn b (Icc 0 S))
    (sol : ∀ r ∈ Icc 0 S, HasDerivAt w (-b r * w r) r)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    w s * Real.exp (-(t-s)*b s) ≤ w t := by
  let f := fun r => Real.log (w r)
  have df (r) (hr : r ∈ Icc 0 S) : HasDerivAt f (-b r) r := by
    simpa only [mul_div_cancel_right₀ _ (pos r hr).ne'] using
      (sol r hr).log (pos r hr).ne'
  have mv {a c : ℝ} (ha : a ∈ Icc 0 S) (hc : c ∈ Icc 0 S) (lt : a < c) :
      ∃ z ∈ Ioo a c, -b z = (f c - f a)/(c-a) := by
    have sub : Icc a c ⊆ Icc 0 S := Icc_subset_Icc ha.1 hc.2
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f lt
      (fun r hr => (df r (sub hr)).continuousAt.continuousWithinAt)
      (fun r hr => (df r (sub (Ioo_subset_Icc_self hr))).differentiableAt.differentiableWithinAt)
    rw [(df z (sub (Ioo_subset_Icc_self hz))).deriv] at e
    exact ⟨z,hz,e⟩
  rw [← Real.log_le_log_iff (mul_pos (pos s hs) (Real.exp_pos _)) (pos t ht),
    Real.log_mul (pos s hs).ne' (Real.exp_pos _).ne',Real.log_exp]
  change f s + _ ≤ f t
  rcases lt_trichotomy s t with h|rfl|h
  · obtain ⟨z,hz,e⟩ := mv hs ht h
    have l := anti hs ⟨hs.1.trans hz.1.le,hz.2.le.trans ht.2⟩ hz.1.le
    linarith only [(eq_div_iff (sub_pos.mpr h).ne').mp e,
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h.le)]
  · simp
  · obtain ⟨z,hz,e⟩ := mv ht hs h
    have l := anti ⟨ht.1.trans hz.1.le,hz.2.le.trans hs.2⟩ hs hz.2.le
    linarith only [(eq_div_iff (sub_pos.mpr h).ne').mp e,
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h.le)]

def marginal (ν : Measure Y) (k : X × Y → ℝ) (v : ℝ → Y → ℝ) (s : ℝ) (x : X) :=
  ∫ y, k (x,y) * v s y ∂ν

variable (d : Depletion μ ν q S k u v)
include d

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem survival_anti (x : X) : AntitoneOn (fun r => u r x) (Icc 0 S) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
  · exact fun r hr => (d.loss₁ r hr x).continuousAt.continuousWithinAt
  · exact fun r hr => (d.loss₁ r (interior_subset hr) x).differentiableAt.differentiableWithinAt
  · intro r hr
    have hh := interior_subset hr
    rw [(d.loss₁ r hh x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [d.scale.1]) ((d.du r hh).2 x))
      (integral_nonneg fun y => mul_nonneg (d.range _).1 ((d.dv r hh).2 y))

theorem survival_support (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (x : X) :
    u s x * Real.exp (-(t-s)*(q/2*marginal ν k v s x)) ≤ u t x := by
  apply support_exp (b := fun r => q/2*marginal ν k v r x) (w := fun r => u r x)
    (fun r hr => by linarith [(d.fraction hr x).1]) _ _ hs ht
  · have i (r) (hr : r ∈ Icc 0 S) : Integrable (fun y => k (x,y)*v r y) ν :=
      .of_bound (((d.kernel.comp (measurable_const.prodMk measurable_id)).mul
        (d.dv r hr).1).aestronglyMeasurable) 16.9 (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.range _).1 ((d.dv r hr).2 y))]
          exact (mul_le_of_le_one_right (d.range _).1 (d.flip.upper hr y)).trans (d.range _).2)
    intro a ha c hc ac
    exact mul_le_mul_of_nonneg_left (integral_mono (i c hc) (i a ha) fun y =>
      mul_le_mul_of_nonneg_left (survival_anti d.flip y ha hc ac) (d.range _).1)
      (by linarith [d.scale.1])
  · intro r hr
    unfold marginal
    convert d.loss₁ r hr x using 1
    ring


def events (k : X × Y → ℝ) (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (s : ℝ) (z : X × Y) :=
  k z * u s z.1 * v s z.2

def hazard (μ : Measure X) (ν : Measure Y) (q : ℝ) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (s : ℝ) (z : X × Y) :=
  q/2*marginal ν k v s z.1 + q/2*marginal μ (fun a => k a.swap) u s z.2

def effective (μ : Measure X) (ν : Measure Y) (q : ℝ) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (s : ℝ) :=
  (∫ z, events k u v s z * hazard μ ν q k u v s z ∂μ.prod ν) /
  (∫ z, events k u v s z ∂μ.prod ν)

theorem rate_pos (hs : s ∈ Icc 0 S) : 0 < eventRate μ ν q k u v s :=
  lt_of_lt_of_le (by positivity) (d.rate hs).1

theorem event_pos (hs : s ∈ Icc 0 S) : 0 < ∫ z, events k u v s z ∂μ.prod ν :=
  pos_of_mul_pos_right (rate_pos d hs) (by linarith [d.scale.1] : 0 ≤ q/4)

theorem marginal_data (hs : s ∈ Icc 0 S) :
    Integrable (marginal ν k v s) μ ∧ ∀ x, ‖marginal ν k v s x‖ ≤ 16.9 := by
  have b (z : X × Y) : ‖k z * v s z.2‖ ≤ 16.9 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.range _).1 ((d.dv s hs).2 _))]
    exact (mul_le_of_le_one_right (d.range _).1 (d.flip.upper hs _)).trans (d.range _).2
  have i : Integrable (fun z => k z * v s z.2) (μ.prod ν) :=
    .of_bound (d.kernel.mul ((d.dv s hs).1.comp measurable_snd)).aestronglyMeasurable
      _ (ae_of_all _ b)
  refine ⟨i.integral_prod_left,fun x => ?_⟩
  simpa [marginal] using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun y => k (x,y)*v s y) (ae_of_all _ fun y => b (x,y))

theorem event_data (hs : s ∈ Icc 0 S) :
    Integrable (events k u v s) (μ.prod ν) ∧ ∀ z, 0 ≤ events k u v s z := by
  have p (z : X × Y) := mul_nonneg (d.range z).1 ((d.du s hs).2 z.1)
  have n (z : X × Y) : 0 ≤ events k u v s z := mul_nonneg (p z) ((d.dv s hs).2 z.2)
  refine ⟨.of_bound ((d.kernel.mul ((d.du s hs).1.comp measurable_fst)).mul
    ((d.dv s hs).1.comp measurable_snd)).aestronglyMeasurable 16.9 (ae_of_all _ ?_),n⟩
  intro z
  change ‖events k u v s z‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (n z)]
  exact (mul_le_of_le_one_right (p z) (d.flip.upper hs _)).trans
    ((mul_le_of_le_one_right (d.range z).1 (d.upper hs _)).trans (d.range z).2)

theorem rate_support (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    Real.exp (-((t-s)*effective μ ν q k u v s)) * eventRate μ ν q k u v s ≤
      eventRate μ ν q k u v t := by
  obtain ⟨i,n⟩ := event_data d hs
  obtain ⟨a,ba⟩ := marginal_data d hs
  obtain ⟨b,bb⟩ := marginal_data d.flip hs
  have ia := i.mul_bdd (a.comp_fst ν).aestronglyMeasurable (ae_of_all _ fun z => ba z.1)
  have ib := i.mul_bdd (b.comp_snd μ).aestronglyMeasurable (ae_of_all _ fun z => bb z.2)
  have iw : Integrable (fun z => events k u v s z * hazard μ ν q k u v s z) (μ.prod ν) := by
    refine ((ia.add ib).const_mul (q/2)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,hazard]
    ring
  unfold eventRate
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by linarith [d.scale.1] : 0 ≤ q/4)
  refine survival_jensen (a:=t-s) i iw (event_data d ht).1 n ?_ ?_
  · intro z
    refine ⟨hazard μ ν q k u v s z,rfl,?_⟩
    unfold hazard
    rw [mul_add,Real.exp_add]
    have u1 := survival_support d hs ht z.1
    have v1 := survival_support d.flip hs ht z.2
    convert mul_le_mul_of_nonneg_left (mul_le_mul u1 v1
      (mul_nonneg ((d.dv s hs).2 _) (Real.exp_pos _).le) ((d.du t ht).2 _)) (d.range z).1 using 1
    all_goals ring
  · unfold effective events
    erw [mul_assoc,div_mul_cancel₀ _ (event_pos d hs).ne']

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
