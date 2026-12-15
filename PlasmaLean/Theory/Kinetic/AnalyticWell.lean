/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.AnalyticAction

/-!
# The analytic single-well theorem (Q-37(b), claim 34, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "Analytic single-well theorem",
pp. 18–19.

An `AnalyticWell` is a field-strength profile `b`, real analytic on a neighbourhood of
`[lo, hi]`, equal to `H` at both ends, with one interior minimum `m < H` at `s₀` and no
stationary points on the two open sides. Arclength is Lebesgue measure on `[lo, hi]`.

* `AnalyticWell.sublevel_eq`: below `H` the sublevel set is `[σ₋(h), σ₊(h)]`.
* `AnalyticWell.sublevel_analyticAt`: the sublevel length is analytic on `(m, H)` (the inverse
  branches are analytic, `analyticAt_localInverse`).
* `AnalyticWell.action_analyticAt`: so is the action (`AnalyticAction.abel_analyticAt`).
* `analytic_single_well`: **if two such wells with the same `H` have equal actions on a set
  with an accumulation point in `(max m₁ m₂, H)`, then `m₁ = m₂` and their sublevel lengths
  coincide at every height.**
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real
open PlasmaLean.Kinetic.MirrorSublevelAction

namespace PlasmaLean.Kinetic.SingleWell

/-- A single analytic well. -/
structure AnalyticWell where
  lo : ℝ
  hi : ℝ
  s₀ : ℝ
  b : ℝ → ℝ
  H : ℝ
  m : ℝ
  lo_lt : lo < s₀
  lt_hi : s₀ < hi
  analytic : ∀ s ∈ Icc lo hi, AnalyticAt ℝ b s
  b_lo : b lo = H
  b_hi : b hi = H
  b_s₀ : b s₀ = m
  m_lt : m < H
  deriv_ne : ∀ s ∈ Ioo lo hi, s ≠ s₀ → deriv b s ≠ 0

namespace AnalyticWell

variable (W : AnalyticWell)

/-- Arclength on the well. -/
def μ : Measure ℝ := volume.restrict (Icc W.lo W.hi)

instance : IsFiniteMeasure W.μ := by
  unfold μ; exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

/-- The field strength, extended by `H` off the well (only its values on `[lo, hi]` matter). -/
def B : ℝ → ℝ := (Icc W.lo W.hi).piecewise W.b fun _ => W.H

/-- The action and the sublevel length of the well. -/
def J (h : ℝ) : ℝ := action W.μ W.B h
def L (h : ℝ) : ℝ := sublevelLength W.μ W.B h

theorem continuousOn_b : ContinuousOn W.b (Icc W.lo W.hi) := fun s hs =>
  (W.analytic s hs).continuousAt.continuousWithinAt

theorem measurable_B : Measurable W.B :=
  W.continuousOn_b.measurable_piecewise continuousOn_const measurableSet_Icc

theorem B_eq {s : ℝ} (hs : s ∈ Icc W.lo W.hi) : W.B s = W.b s := by
  simp only [B, piecewise_eq_of_mem _ _ _ hs]

private theorem injOn_side {x y : ℝ} (hsub : Icc x y ⊆ Icc W.lo W.hi)
    (hs₀ : W.s₀ ∉ Ioo x y) : InjOn W.b (Icc x y) := by
  intro u hu v hv huv
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero h (W.continuousOn_b.mono
      ((Icc_subset_Icc hu.1 hv.2).trans hsub)) huv
    refine W.deriv_ne c ⟨?_, ?_⟩ ?_ hd
    · exact lt_of_le_of_lt (hsub ⟨hu.1, hu.2⟩).1 hc.1
    · exact lt_of_lt_of_le hc.2 (hsub ⟨hv.1, hv.2⟩).2
    · rintro rfl; exact hs₀ ⟨hu.1.trans_lt hc.1, hc.2.trans_le hv.2⟩
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero h (W.continuousOn_b.mono
      ((Icc_subset_Icc hv.1 hu.2).trans hsub)) huv.symm
    refine W.deriv_ne c ⟨?_, ?_⟩ ?_ hd
    · exact lt_of_le_of_lt (hsub ⟨hv.1, hv.2⟩).1 hc.1
    · exact lt_of_lt_of_le hc.2 (hsub ⟨hu.1, hu.2⟩).2
    · rintro rfl; exact hs₀ ⟨hv.1.trans_lt hc.1, hc.2.trans_le hu.2⟩

theorem strictMonoOn_right : StrictMonoOn W.b (Icc W.s₀ W.hi) :=
  ContinuousOn.strictMonoOn_of_injOn_Icc W.lt_hi.le (by rw [W.b_s₀, W.b_hi]; exact W.m_lt.le)
    (W.continuousOn_b.mono (Icc_subset_Icc W.lo_lt.le le_rfl))
    (W.injOn_side (Icc_subset_Icc W.lo_lt.le le_rfl) fun h => lt_irrefl _ h.1)

theorem strictAntiOn_left : StrictAntiOn W.b (Icc W.lo W.s₀) :=
  ContinuousOn.strictAntiOn_of_injOn_Icc W.lo_lt.le (by rw [W.b_s₀, W.b_lo]; exact W.m_lt.le)
    (W.continuousOn_b.mono (Icc_subset_Icc le_rfl W.lt_hi.le))
    (W.injOn_side (Icc_subset_Icc le_rfl W.lt_hi.le) fun h => lt_irrefl _ h.2)

theorem m_le {s : ℝ} (hs : s ∈ Icc W.lo W.hi) : W.m ≤ W.b s := by
  rw [← W.b_s₀]
  rcases le_total s W.s₀ with h | h
  · exact W.strictAntiOn_left.antitoneOn ⟨hs.1, h⟩ ⟨W.lo_lt.le, le_rfl⟩ h
  · exact W.strictMonoOn_right.monotoneOn ⟨le_rfl, W.lt_hi.le⟩ ⟨h, hs.2⟩ h

theorem m_lt_of_ne {s : ℝ} (hs : s ∈ Icc W.lo W.hi) (hne : s ≠ W.s₀) : W.m < W.b s := by
  rw [← W.b_s₀]
  rcases lt_or_gt_of_ne hne with h | h
  · exact W.strictAntiOn_left ⟨hs.1, h.le⟩ ⟨W.lo_lt.le, le_rfl⟩ h
  · exact W.strictMonoOn_right ⟨le_rfl, W.lt_hi.le⟩ ⟨h.le, hs.2⟩ h

theorem le_H {s : ℝ} (hs : s ∈ Icc W.lo W.hi) : W.b s ≤ W.H := by
  rcases le_total s W.s₀ with h | h
  · rw [← W.b_lo]; exact W.strictAntiOn_left.antitoneOn ⟨le_rfl, W.lo_lt.le⟩ ⟨hs.1, h⟩ hs.1
  · rw [← W.b_hi]; exact W.strictMonoOn_right.monotoneOn ⟨h, hs.2⟩ ⟨W.lt_hi.le, le_rfl⟩ hs.2

theorem lt_H {s : ℝ} (hs : s ∈ Ioo W.lo W.hi) : W.b s < W.H := by
  rcases le_total s W.s₀ with h | h
  · rw [← W.b_lo]; exact W.strictAntiOn_left ⟨le_rfl, W.lo_lt.le⟩ ⟨hs.1.le, h⟩ hs.1
  · rw [← W.b_hi]; exact W.strictMonoOn_right ⟨h, hs.2.le⟩ ⟨W.lt_hi.le, le_rfl⟩ hs.2

theorem floor : ∀ᵐ s ∂W.μ, W.m ≤ W.B s :=
  ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by rw [W.B_eq hs]; exact W.m_le hs

/-! ### The inverse branches -/

/-- The ascending inverse branch. -/
def σp (h : ℝ) : ℝ := Function.invFunOn W.b (Icc W.s₀ W.hi) h
/-- The descending inverse branch. -/
def σm (h : ℝ) : ℝ := Function.invFunOn W.b (Icc W.lo W.s₀) h

theorem σp_spec {h : ℝ} (hh : h ∈ Icc W.m W.H) : W.σp h ∈ Icc W.s₀ W.hi ∧ W.b (W.σp h) = h := by
  have hex : ∃ s ∈ Icc W.s₀ W.hi, W.b s = h := by
    have := intermediate_value_Icc W.lt_hi.le
      (W.continuousOn_b.mono (Icc_subset_Icc W.lo_lt.le le_rfl))
    rw [W.b_s₀, W.b_hi] at this
    exact this hh
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

theorem σm_spec {h : ℝ} (hh : h ∈ Icc W.m W.H) : W.σm h ∈ Icc W.lo W.s₀ ∧ W.b (W.σm h) = h := by
  have hex : ∃ s ∈ Icc W.lo W.s₀, W.b s = h := by
    have := intermediate_value_Icc' W.lo_lt.le
      (W.continuousOn_b.mono (Icc_subset_Icc le_rfl W.lt_hi.le))
    rw [W.b_s₀, W.b_lo] at this
    exact this hh
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- **The sublevel set** below `H` is the interval between the two branches. -/
theorem sublevel_eq {h : ℝ} (hh : h ∈ Icc W.m W.H) :
    {s | W.B s ≤ h} ∩ Icc W.lo W.hi = Icc (W.σm h) (W.σp h) := by
  obtain ⟨hp, hpb⟩ := W.σp_spec hh
  obtain ⟨hm, hmb⟩ := W.σm_spec hh
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hs, hs'⟩
    rw [W.B_eq hs'] at hs
    rcases le_total s W.s₀ with h1 | h1
    · refine ⟨?_, h1.trans hp.1⟩
      rw [← hmb] at hs
      exact (W.strictAntiOn_left.le_iff_ge ⟨hs'.1, h1⟩ hm).mp hs
    · refine ⟨hm.2.trans h1, ?_⟩
      rw [← hpb] at hs
      exact (W.strictMonoOn_right.le_iff_le ⟨h1, hs'.2⟩ hp).mp hs
  · rintro ⟨h1, h2⟩
    have hs' : s ∈ Icc W.lo W.hi := ⟨hm.1.trans h1, h2.trans hp.2⟩
    refine ⟨?_, hs'⟩
    rw [W.B_eq hs']
    rcases le_total s W.s₀ with h3 | h3
    · rw [← hmb]; exact W.strictAntiOn_left.antitoneOn hm ⟨hs'.1, h3⟩ h1
    · rw [← hpb]; exact W.strictMonoOn_right.monotoneOn ⟨h3, hs'.2⟩ hp h2

theorem L_eq {h : ℝ} (hh : h ∈ Icc W.m W.H) : W.L h = W.σp h - W.σm h := by
  have hle : W.σm h ≤ W.σp h := (W.σm_spec hh).1.2.trans (W.σp_spec hh).1.1
  rw [L, sublevelLength, μ, measureReal_restrict_apply
    (measurableSet_le W.measurable_B measurable_const), W.sublevel_eq hh,
    Real.volume_real_Icc_of_le hle]

/-! ### Analyticity of the sublevel length and of the action -/

private theorem exists_analytic_inverse {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hd : deriv f x ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y :=
  ⟨_, hf.analyticAt_localInverse hd,
    (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds,
    hf.hasStrictDerivAt.eventually_right_inverse hd⟩

/-- An inverse branch on a side `[p, q]` of the well is analytic at interior heights. -/
private theorem branch_analyticAt {p q : ℝ} (hpq : Icc p q ⊆ Icc W.lo W.hi)
    (hinj : InjOn W.b (Icc p q)) (σ : ℝ → ℝ)
    (hσ : ∀ y ∈ Icc W.m W.H, σ y ∈ Icc p q ∧ W.b (σ y) = y)
    {h : ℝ} (hh : h ∈ Ioo W.m W.H) (hint : σ h ∈ Ioo p q) (hs₀ : σ h ≠ W.s₀) :
    AnalyticAt ℝ σ h := by
  set x := σ h with hx
  have hxI : x ∈ Icc W.lo W.hi := hpq (Ioo_subset_Icc_self hint)
  have hxO : x ∈ Ioo W.lo W.hi :=
    ⟨lt_of_le_of_lt (hpq ⟨le_rfl, (hint.1.trans hint.2).le⟩).1 hint.1,
      lt_of_lt_of_le hint.2 (hpq ⟨(hint.1.trans hint.2).le, le_rfl⟩).2⟩
  obtain ⟨g, hga, hgx, hgr⟩ := exists_analytic_inverse (W.analytic x hxI) (W.deriv_ne x hxO hs₀)
  have hbx : W.b x = h := (hσ h (Ioo_subset_Icc_self hh)).2
  rw [hbx] at hga hgx hgr
  refine hga.congr ?_
  have hgc : Tendsto g (𝓝 h) (𝓝 x) := by
    have := hga.continuousAt.tendsto; rwa [hgx] at this
  filter_upwards [hgr, hgc (Ioo_mem_nhds hint.1 hint.2), Ioo_mem_nhds hh.1 hh.2]
    with y hy1 hy2 hy3
  have hs := hσ y (Ioo_subset_Icc_self hy3)
  exact hinj (Ioo_subset_Icc_self hy2) hs.1 (hy1.trans hs.2.symm)

theorem σp_analyticAt {h : ℝ} (hh : h ∈ Ioo W.m W.H) : AnalyticAt ℝ W.σp h := by
  obtain ⟨hp, hpb⟩ := W.σp_spec (Ioo_subset_Icc_self hh)
  have hne0 : W.σp h ≠ W.s₀ := fun e => by rw [e, W.b_s₀] at hpb; exact hh.1.ne hpb
  have hne1 : W.σp h ≠ W.hi := fun e => by rw [e, W.b_hi] at hpb; exact hh.2.ne' hpb
  exact W.branch_analyticAt (Icc_subset_Icc W.lo_lt.le le_rfl) W.strictMonoOn_right.injOn
    W.σp (fun y hy => W.σp_spec hy) hh ⟨lt_of_le_of_ne hp.1 (Ne.symm hne0),
      lt_of_le_of_ne hp.2 hne1⟩ hne0

theorem σm_analyticAt {h : ℝ} (hh : h ∈ Ioo W.m W.H) : AnalyticAt ℝ W.σm h := by
  obtain ⟨hp, hpb⟩ := W.σm_spec (Ioo_subset_Icc_self hh)
  have hne0 : W.σm h ≠ W.s₀ := fun e => by rw [e, W.b_s₀] at hpb; exact hh.1.ne hpb
  have hne1 : W.σm h ≠ W.lo := fun e => by rw [e, W.b_lo] at hpb; exact hh.2.ne' hpb
  exact W.branch_analyticAt (Icc_subset_Icc le_rfl W.lt_hi.le) W.strictAntiOn_left.injOn
    W.σm (fun y hy => W.σm_spec hy) hh ⟨lt_of_le_of_ne hp.1 (Ne.symm hne1),
      lt_of_le_of_ne hp.2 hne0⟩ hne0

/-- **The sublevel length is analytic** on `(m, H)`. -/
theorem L_analyticAt {h : ℝ} (hh : h ∈ Ioo W.m W.H) : AnalyticAt ℝ W.L h := by
  refine ((W.σp_analyticAt hh).sub (W.σm_analyticAt hh)).congr ?_
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with y hy
  exact (W.L_eq (Ioo_subset_Icc_self hy)).symm

/-- **The action is analytic** on `(m, H)`. -/
theorem J_analyticAt {h : ℝ} (hh : h ∈ Ioo W.m W.H) : AnalyticAt ℝ W.J h := by
  have ha := AnalyticAction.abel_analyticAt hh.1
    (AbelWell.sublevel_integrableOn W.μ W.B W.m h) (W.L_analyticAt hh)
  refine (ha.div_const (c := √2)).congr ?_
  filter_upwards [lt_mem_nhds hh.1] with y hy
  exact (AbelWell.action_eq_abel W.μ W.measurable_B.aemeasurable W.floor hy.le).symm

/-! ### The action at and below the floor -/

theorem J_continuousAt (h₀ : ℝ) : ContinuousAt W.J h₀ := by
  refine continuousAt_of_dominated (bound := fun _ => √(2 * (h₀ + 1 - W.m)))
    (Eventually.of_forall fun h => (by fun_prop : Continuous fun x : ℝ =>
      √(2 * (h - x))).comp_aestronglyMeasurable W.measurable_B.aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun s => by fun_prop)
  filter_upwards [Ioo_mem_nhds (show h₀ - 1 < h₀ by linarith) (show h₀ < h₀ + 1 by linarith)]
    with h hh
  filter_upwards [W.floor] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith [hh.2])

theorem J_eq_zero {h : ℝ} (hh : h ≤ W.m) : W.J h = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [W.floor] with s hs
  exact Real.sqrt_eq_zero'.mpr (by linarith)

theorem J_pos {h : ℝ} (hh : W.m < h) : 0 < W.J h := by
  have hint : Integrable (fun s => √(2 * (h - W.B s))) W.μ := by
    refine (integrable_const √(2 * (h - W.m))).mono' ((by fun_prop : Continuous fun s =>
      √(2 * (h - s))).comp_aestronglyMeasurable W.measurable_B.aestronglyMeasurable) ?_
    filter_upwards [W.floor] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  refine (integral_pos_iff_support_of_nonneg (fun s => Real.sqrt_nonneg _) hint).mpr ?_
  -- a neighbourhood of the minimum lies below `h`
  have hev : ∀ᶠ s in 𝓝 W.s₀, W.b s < h ∧ s ∈ Ioo W.lo W.hi :=
    ((W.analytic W.s₀ ⟨W.lo_lt.le, W.lt_hi.le⟩).continuousAt.eventually
      (gt_mem_nhds (by rw [W.b_s₀]; exact hh))).and (Ioo_mem_nhds W.lo_lt W.lt_hi)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : Ioo (W.s₀ - ε) (W.s₀ + ε) ⊆ Function.support (fun s => √(2 * (h - W.B s))) ∩
      Icc W.lo W.hi := by
    intro s hs
    have hd : dist s W.s₀ < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨h1, h2⟩ := hball hd
    refine ⟨?_, Ioo_subset_Icc_self h2⟩
    rw [Function.mem_support, W.B_eq (Ioo_subset_Icc_self h2)]
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  calc (0 : ENNReal) < volume (Ioo (W.s₀ - ε) (W.s₀ + ε)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    _ ≤ _ := by rw [μ, Measure.restrict_apply' measurableSet_Icc]; exact measure_mono hsub

/-! ### The sublevel length below the floor and above `H` -/

theorem L_eq_zero {h : ℝ} (hh : h < W.m) : W.L h = 0 := by
  rw [L, sublevelLength, μ, measureReal_restrict_apply
    (measurableSet_le W.measurable_B measurable_const)]
  convert measureReal_empty (μ := volume)
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hs hs'
  rw [W.B_eq hs'] at hs
  linarith [W.m_le hs']

theorem L_eq_total {h : ℝ} (hh : W.H ≤ h) : W.L h = W.hi - W.lo := by
  rw [L, sublevelLength, μ, measureReal_restrict_apply
    (measurableSet_le W.measurable_B measurable_const)]
  rw [show {s | W.B s ≤ h} ∩ Icc W.lo W.hi = Icc W.lo W.hi from
    inter_eq_right.mpr fun s hs => by
      change W.B s ≤ h; rw [W.B_eq hs]; exact (W.le_H hs).trans hh,
    Real.volume_real_Icc_of_le (W.lo_lt.trans W.lt_hi).le]

/-- Heights approaching `H` from below. -/
def hseq (n : ℕ) : ℝ := W.H - (W.H - W.m) / (n + 2)

theorem hseq_mem (n : ℕ) : W.hseq n ∈ Ico W.m W.H := by
  have h1 : 0 < W.H - W.m := by linarith [W.m_lt]
  have h2 : (W.H - W.m) / (n + 2) ≤ W.H - W.m :=
    div_le_self h1.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  exact ⟨by unfold hseq; linarith, by unfold hseq; linarith [div_pos h1 (by positivity :
    (0 : ℝ) < n + 2)]⟩

theorem L_tendsto_total : Tendsto (fun n => W.L (W.hseq n)) atTop (𝓝 (W.hi - W.lo)) := by
  have h1 : 0 < W.H - W.m := by linarith [W.m_lt]
  set E : ℕ → Set ℝ := fun n => {s | W.B s ≤ W.hseq n} with hE
  have hmono : Monotone E := by
    intro i j hij s hs
    change W.B s ≤ W.hseq j
    refine le_trans (hs : W.B s ≤ W.hseq i) ?_
    unfold hseq
    have : (i : ℝ) + 2 ≤ j + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    linarith [div_le_div_of_nonneg_left h1.le (by positivity) this]
  have hU : W.μ (⋃ n, E n) = W.μ univ := by
    refine measure_congr (ae_eq_univ.mpr ?_)
    rw [μ, Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null (t := {W.lo, W.hi}) ?_ (Finite.measure_zero (by simp) _)
    rintro s ⟨hs, hs'⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hlt : W.b s < W.H := W.lt_H ⟨lt_of_le_of_ne hs'.1 (Ne.symm hne.1),
      lt_of_le_of_ne hs'.2 hne.2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((W.H - W.m) / (W.H - W.b s))
    refine hs (mem_iUnion.mpr ⟨n, ?_⟩)
    change W.B s ≤ W.hseq n
    rw [W.B_eq hs']
    unfold hseq
    have hpos : 0 < W.H - W.b s := by linarith
    rw [div_lt_iff₀ hpos] at hn
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith
  have ht := tendsto_measure_iUnion_atTop (μ := W.μ) hmono
  rw [hU] at ht
  have htot : (W.μ univ).toReal = W.hi - W.lo := by
    rw [μ, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [W.lo_lt, W.lt_hi])]
  rw [← htot]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end AnalyticWell

/-! ### The theorem -/

open AnalyticWell in
private theorem floors_differ (W₁ W₂ : AnalyticWell) (hH : W₁.H = W₂.H) (hlt : W₁.m < W₂.m)
    (heq : EqOn W₁.J W₂.J (Ioo W₂.m W₁.H)) : False := by
  have hm2 : W₂.m < W₁.H := hH ▸ W₂.m_lt
  have hev : W₁.J =ᶠ[𝓝[>] W₂.m] W₂.J := by
    filter_upwards [Ioo_mem_nhdsGT hm2] with h hh using heq hh
  have h1 := (W₁.J_continuousAt W₂.m).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi W₂.m))
  have h2 := (W₂.J_continuousAt W₂.m).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi W₂.m))
  have := tendsto_nhds_unique (h1.congr' hev) h2
  rw [W₂.J_eq_zero le_rfl] at this
  exact (W₁.J_pos hlt).ne' this

/-- **Analytic single-well theorem** (claim 34). Two analytic single wells with the same
ceiling `H` whose actions agree on a set accumulating at a height in `(max m₁ m₂, H)` have the
same minimum and the same sublevel length at every height. -/
theorem analytic_single_well (W₁ W₂ : AnalyticWell) (hH : W₁.H = W₂.H) {h₀ : ℝ}
    (hh₀ : h₀ ∈ Ioo (max W₁.m W₂.m) W₁.H) (freq : ∃ᶠ h in 𝓝[≠] h₀, W₁.J h = W₂.J h) :
    W₁.m = W₂.m ∧ ∀ h, W₁.L h = W₂.L h := by
  have an1 : AnalyticOnNhd ℝ W₁.J (Ioo (max W₁.m W₂.m) W₁.H) := fun h hh =>
    W₁.J_analyticAt ⟨(le_max_left _ _).trans_lt hh.1, hh.2⟩
  have an2 : AnalyticOnNhd ℝ W₂.J (Ioo (max W₁.m W₂.m) W₁.H) := fun h hh =>
    W₂.J_analyticAt ⟨(le_max_right _ _).trans_lt hh.1, hH ▸ hh.2⟩
  have heq := an1.eqOn_of_preconnected_of_frequently_eq an2 isPreconnected_Ioo hh₀ freq
  have hm : W₁.m = W₂.m := by
    rcases lt_trichotomy W₁.m W₂.m with h | h | h
    · exact (floors_differ W₁ W₂ hH h (by rwa [max_eq_right h.le] at heq)).elim
    · exact h
    · refine (floors_differ W₂ W₁ hH.symm h fun x hx => (heq ?_).symm).elim
      rw [max_eq_left h.le]; rwa [← hH] at hx
  refine ⟨hm, ?_⟩
  have hfl2 : ∀ᵐ s ∂W₂.μ, W₁.m ≤ W₂.B s := hm ▸ W₂.floor
  have hbelow : ∀ b ∈ Ico W₁.m W₁.H, W₁.L b = W₂.L b := by
    refine MirrorSublevelInverse.sublevels_eq_of_analytic_actions W₁.μ W₂.μ W₁.measurable_B
      W₂.measurable_B W₁.floor hfl2 (fun h hh => W₁.J_analyticAt hh) (fun h hh => ?_)
      (by rw [← hm, max_self] at hh₀; exact hh₀) freq
    exact W₂.J_analyticAt ⟨hm ▸ hh.1, hH ▸ hh.2⟩
  intro h
  rcases lt_or_ge h W₁.m with h1 | h1
  · rw [W₁.L_eq_zero h1, W₂.L_eq_zero (hm ▸ h1)]
  rcases lt_or_ge h W₁.H with h2 | h2
  · exact hbelow h ⟨h1, h2⟩
  rw [W₁.L_eq_total h2, W₂.L_eq_total (hH ▸ h2)]
  have hs_eq : ∀ n, W₁.hseq n = W₂.hseq n := fun n => by
    unfold AnalyticWell.hseq; rw [hm, hH]
  refine tendsto_nhds_unique W₁.L_tendsto_total ?_
  refine W₂.L_tendsto_total.congr fun n => ?_
  rw [← hs_eq n]
  exact (hbelow _ (W₁.hseq_mem n)).symm


end PlasmaLean.Kinetic.SingleWell
