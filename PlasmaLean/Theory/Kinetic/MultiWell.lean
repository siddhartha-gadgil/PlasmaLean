/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MaxGerm
public import PlasmaLean.Theory.Kinetic.MorseCoordinate
public import PlasmaLean.Theory.Kinetic.MirrorSublevelInverse

/-!
# The multiple-well continuation, case 1 (Q-37(b), claim 36, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "A multiple-well result", p. 19,
case 1: cells between successive maxima of height `H`, analytic profile, every critical point
above the common minimum value `m` a nondegenerate maximum. Equality of total actions near the
top propagates down through every interior maximum height ("identity above forces identity of
both the analytic and logarithmic germs, hence identity below"), and gives equality of the
minima, of the total actions and of the total sublevel lengths at every height.

Pieces. `piece b α β h = ∫_α^β √(2(h − b))`.

* `piece_analyticAt_of_sublevel`: by the layer cake (`AbelWell.action_eq_abel`) a piece is
  analytic at `c` when its sublevel length is (`AnalyticAction.abel_analyticAt`).
* `piece_analyticAt_below`, `piece_eventually_zero_above`: pieces strictly below or above `c`.
* `crossing_local`: a window around a regular point of height `c` is analytic at `c` (the
  sublevel length is an analytic inverse branch).
* `max_local`: a window around a nondegenerate maximum of height `c` has an analytic-plus-log
  germ at `c` (Morse coordinate `MorseCoordinate.morse_coordinate` and
  `MaxGerm.maxPiece_logGerm`).

Cells and the theorem.

* `Cell`: the hypotheses of case 1. Only "every critical point above `m` is a nondegenerate
  maximum" is assumed; degenerate minima at the level `m` are allowed.
* `Cell.J_logGerm`: **the total action has an analytic-plus-log germ at every height of
  `(m, H)`** (a sweep from `lo` to `hi` over windows of the three local kinds).
* `J_eq_of_top`: equality just below `H` propagates down to `max m₁ m₂`.
* `multi_well_case_one`: **equal minima, equal total sublevel lengths and equal total actions at
  every height.**
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real MeasureTheory
open scoped Interval
open PlasmaLean.Kinetic.MirrorSublevelAction (action sublevelLength)
open PlasmaLean.Kinetic.LogGerm (HasLogGerm)

namespace PlasmaLean.Kinetic.MultiWell

/-- The action of the part `[α, β]` of a profile at height `h`. -/
def piece (b : ℝ → ℝ) (α β h : ℝ) : ℝ := ∫ s in α..β, √(2 * (h - b s))

theorem piece_eq_action {b : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) (h : ℝ) :
    piece b α β h = action (volume.restrict (Icc α β)) b h := by
  rw [piece, action, intervalIntegral.integral_of_le hαβ, integral_Icc_eq_integral_Ioc]

theorem piece_add {b : ℝ → ℝ} {α β γ : ℝ} (hb : ContinuousOn b (uIcc α γ))
    (hβ : β ∈ uIcc α γ) (h : ℝ) : piece b α β h + piece b β γ h = piece b α γ h := by
  have hc : ContinuousOn (fun s => √(2 * (h - b s))) (uIcc α γ) :=
    (continuousOn_const.mul (continuousOn_const.sub hb)).sqrt
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.mono (uIcc_subset_uIcc left_mem_uIcc hβ)).intervalIntegrable
    (hc.mono (uIcc_subset_uIcc hβ right_mem_uIcc)).intervalIntegrable

/-- Reflection `s ↦ −s`. -/
theorem piece_neg (b : ℝ → ℝ) (α β h : ℝ) :
    piece (fun s => b (-s)) (-β) (-α) h = piece b α β h := by
  rw [piece, piece, intervalIntegral.integral_comp_neg (fun s => √(2 * (h - b s))), neg_neg,
    neg_neg]

private theorem exists_ball {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ s in 𝓝 x, P s) :
    ∃ ε > 0, ∀ s, |s - x| < ε → P s := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ε, hε, fun s hs => hP (by rwa [Real.dist_eq])⟩

private theorem abs_lt_of_mem {s x δ : ℝ} (hs : s ∈ Ioo (x - δ) (x + δ)) : |s - x| < δ :=
  abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-! ### Pieces through the layer cake -/

/-- A piece whose sublevel length is analytic at `c` (above its floor) is analytic at `c`. -/
theorem piece_analyticAt_of_sublevel {b : ℝ → ℝ} {α β m c : ℝ} (hαβ : α ≤ β)
    (hb : ContinuousOn b (Icc α β)) (hm : ∀ s ∈ Icc α β, m ≤ b s) (hmc : m < c)
    (hℓ : AnalyticAt ℝ (sublevelLength (volume.restrict (Icc α β)) b) c) :
    AnalyticAt ℝ (piece b α β) c := by
  set μ := volume.restrict (Icc α β)
  have hmeas : AEMeasurable b μ := hb.aemeasurable measurableSet_Icc
  have hfloor : ∀ᵐ s ∂μ, m ≤ b s := ae_restrict_of_forall_mem measurableSet_Icc hm
  have hint : IntegrableOn (sublevelLength μ b) (Ioc m c) :=
    ((AbelWell.sublevelLength_mono μ b).intervalIntegrable (a := m) (b := c)).1
  have ha := (AnalyticAction.abel_analyticAt hmc hint hℓ).mul (analyticAt_const (v := (√2)⁻¹))
  refine ha.congr ?_
  filter_upwards [lt_mem_nhds hmc] with h hh
  rw [piece_eq_action hαβ, AbelWell.action_eq_abel μ hmeas hfloor hh.le, div_eq_mul_inv]
  rfl

/-- A piece strictly below `c` is analytic at `c`. -/
theorem piece_analyticAt_below {b : ℝ → ℝ} {α β c : ℝ} (hαβ : α ≤ β)
    (hb : ContinuousOn b (Icc α β)) (hlt : ∀ s ∈ Icc α β, b s < c) :
    AnalyticAt ℝ (piece b α β) c := by
  obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hαβ) hb
  obtain ⟨s₂, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hαβ) hb
  refine piece_analyticAt_of_sublevel hαβ hb (m := b s₂) (fun s hs => isMinOn_iff.mp hmin s hs)
    ((isMinOn_iff.mp hmin s₁ hs₁).trans_lt (hlt s₁ hs₁)) ?_
  refine (analyticAt_const (v := β - α)).congr ?_
  filter_upwards [lt_mem_nhds (hlt s₁ hs₁)] with u hu
  rw [sublevelLength, measureReal_restrict_apply' measurableSet_Icc]
  have : {x | b x ≤ u} ∩ Icc α β = Icc α β :=
    inter_eq_right.mpr fun s hs => (isMaxOn_iff.mp hmax s hs).trans hu.le
  rw [this, Real.volume_real_Icc_of_le hαβ]

/-- A piece strictly above `c` vanishes near `c`. -/
theorem piece_eventually_zero_above {b : ℝ → ℝ} {α β c : ℝ} (hαβ : α ≤ β)
    (hb : ContinuousOn b (Icc α β)) (hgt : ∀ s ∈ Icc α β, c < b s) :
    ∀ᶠ h in 𝓝 c, piece b α β h = 0 := by
  obtain ⟨s₂, hs₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hαβ) hb
  filter_upwards [gt_mem_nhds (hgt s₂ hs₂)] with h hh
  rw [piece]
  refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hαβ] at hs
  have := isMinOn_iff.mp hmin s hs
  simp only [Real.sqrt_eq_zero'.mpr (by linarith : 2 * (h - b s) ≤ 0)]

theorem piece_analyticAt_above {b : ℝ → ℝ} {α β c : ℝ} (hαβ : α ≤ β)
    (hb : ContinuousOn b (Icc α β)) (hgt : ∀ s ∈ Icc α β, c < b s) :
    AnalyticAt ℝ (piece b α β) c :=
  (analyticAt_const (v := (0 : ℝ))).congr
    ((piece_eventually_zero_above hαβ hb hgt).mono fun _ h => h.symm)

/-! ### A regular crossing -/

private theorem crossing_inc {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x)
    (hd : 0 < deriv b x) :
    ∃ δ > 0, (∀ s ∈ Ioo (x - δ) (x + δ), s ≠ x → b s ≠ b x) ∧
      ∀ y z, x - δ < y → y < x → x < z → z < x + δ → AnalyticAt ℝ (piece b y z) (b x) := by
  obtain ⟨σ, hσa, hσx, hσr, -, -⟩ := MorseCoordinate.exists_analytic_inverse hb hd.ne'
  have hnear : ∀ᶠ s in 𝓝 x, AnalyticAt ℝ b s ∧ 0 < deriv b s :=
    hb.eventually_analyticAt.and (hb.deriv.continuousAt.eventually (lt_mem_nhds hd))
  obtain ⟨δ, hδ, hP⟩ := exists_ball hnear
  have hmono : ∀ y z, x - δ < y → z < x + δ → StrictMonoOn b (Icc y z) := by
    intro y z hy hz
    have hin : ∀ s ∈ Icc y z, |s - x| < δ := fun s hs =>
      abs_lt_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc y z)
      (fun s hs => (hP s (hin s hs)).1.continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    exact (hP s (hin s (Ioo_subset_Icc_self hs))).2
  refine ⟨δ, hδ, fun s hs hsx => ?_, fun y z hy hyx hxz hz => ?_⟩
  · rcases lt_or_gt_of_ne hsx with h | h
    · exact (hmono s x hs.1 (by linarith) ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h).ne
    · exact (hmono x s (by linarith) hs.2 ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h).ne'
  have hm := hmono y z hy hz
  have hyz : y ≤ z := by linarith
  have hcont : ContinuousOn b (Icc y z) := fun s hs =>
    (hP s (abs_lt_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1.continuousAt
      |>.continuousWithinAt
  have hyI : y ∈ Icc y z := ⟨le_rfl, hyz⟩
  have hxI : x ∈ Icc y z := ⟨hyx.le, hxz.le⟩
  refine piece_analyticAt_of_sublevel hyz hcont (m := b y)
    (fun s hs => hm.monotoneOn hyI hs hs.1) (hm hyI hxI hyx) ?_
  refine (hσa.sub (analyticAt_const (v := y))).congr ?_
  have hσt : Tendsto σ (𝓝 (b x)) (𝓝 x) := by
    have := hσa.continuousAt.tendsto; rwa [hσx] at this
  filter_upwards [hσr, hσt.eventually (Ioo_mem_nhds hyx hxz)] with u hu1 hu2
  have hσI : σ u ∈ Icc y z := Ioo_subset_Icc_self hu2
  rw [sublevelLength, measureReal_restrict_apply' measurableSet_Icc]
  have : {s | b s ≤ u} ∩ Icc y z = Icc y (σ u) := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, (hm.le_iff_le ⟨h2, h3⟩ hσI).mp (by rw [hu1]; exact h1)⟩
    · rintro ⟨h2, h3⟩
      have hsI : s ∈ Icc y z := ⟨h2, h3.trans hσI.2⟩
      have := hm.monotoneOn hsI hσI h3
      rw [hu1] at this
      exact ⟨this, h2, hsI.2⟩
  rw [this, Real.volume_real_Icc_of_le hσI.1]
  rfl

/-- **A regular crossing.** Around a point of height `c` with `b' ≠ 0`, every window is
analytic at `c`, and `b ≠ c` on the punctured window. -/
theorem crossing_local {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x) (hd : deriv b x ≠ 0) :
    ∃ δ > 0, (∀ s ∈ Ioo (x - δ) (x + δ), s ≠ x → b s ≠ b x) ∧
      ∀ y z, x - δ < y → y < x → x < z → z < x + δ → AnalyticAt ℝ (piece b y z) (b x) := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · set b' : ℝ → ℝ := fun s => b (-s) with hb'
    have hb'a : AnalyticAt ℝ b' (-x) := by
      have : AnalyticAt ℝ b (-(-x)) := by rwa [neg_neg]
      exact this.comp (analyticAt_id.neg)
    have hd' : 0 < deriv b' (-x) := by
      rw [hb', deriv_comp_neg, neg_neg]; linarith
    obtain ⟨δ, hδ, hne, han⟩ := crossing_inc hb'a hd'
    have hb'x : b' (-x) = b x := by simp [hb']
    rw [hb'x] at hne han
    refine ⟨δ, hδ, fun s hs hsx => ?_, fun y z hy hyx hxz hz => ?_⟩
    · have := hne (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_injective.ne hsx)
      simpa [hb'] using this
    · have := han (-z) (-y) (by linarith) (by linarith) (by linarith) (by linarith)
      refine this.congr (Eventually.of_forall fun h => ?_)
      rw [hb', piece_neg]
  · exact crossing_inc hb hpos

/-! ### A nondegenerate maximum -/

/-- **A nondegenerate maximum.** Around a nondegenerate maximum of height `c`, every window
has an analytic-plus-log germ at `c`, and `b < c` on the punctured window. -/
theorem max_local {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x) (h1 : deriv b x = 0)
    (h2 : deriv (deriv b) x < 0) :
    ∃ δ > 0, (∀ s ∈ Ioo (x - δ) (x + δ), s ≠ x → b s < b x) ∧
      ∀ y z, x - δ < y → y < x → x < z → z < x + δ → HasLogGerm (piece b y z) (b x) := by
  have hsm := MorseCoordinate.strict_max hb h1 h2
  rw [eventually_nhdsWithin_iff] at hsm
  obtain ⟨δ, hδ, hP⟩ := exists_ball (hsm.and hb.eventually_analyticAt)
  refine ⟨δ, hδ, fun s hs hsx => (hP s (abs_lt_of_mem hs)).1 hsx,
    fun y z hy hyx hxz hz => ?_⟩
  set c := b x with hc
  have hwin : ∀ s ∈ Icc y z, |s - x| < δ := fun s hs =>
    abs_lt_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbc : ContinuousOn b (Icc y z) := fun s hs =>
    (hP s (hwin s hs)).2.continuousAt.continuousWithinAt
  obtain ⟨g, hga, hg0, hgd, hgb⟩ := MorseCoordinate.morse_coordinate hb h1 h2
  obtain ⟨ρ₀, hρ₀, hM⟩ := MaxGerm.maxPiece_logGerm hga.deriv
  have hgt : Tendsto g (𝓝 0) (𝓝 x) := hg0 ▸ hga.continuousAt.tendsto
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), AnalyticAt ℝ g u ∧ b (g u) = c - u ^ 2 ∧
      g u ∈ Ioo y z ∧ 0 < deriv g u :=
    hga.eventually_analyticAt.and (hgb.and ((hgt.eventually (Ioo_mem_nhds hyx hxz)).and
      (hga.deriv.continuousAt.eventually (lt_mem_nhds hgd))))
  obtain ⟨ε, hε, hQ⟩ := exists_ball hnear
  set ρ := min ε ρ₀ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρε : ρ < ε := by
    have := min_le_left ε ρ₀; rw [hρdef]; linarith
  have hρρ₀ : ρ < ρ₀ := by
    have := min_le_right ε ρ₀; rw [hρdef]; linarith
  have hQ' : ∀ u ∈ Icc (-ρ) ρ, AnalyticAt ℝ g u ∧ b (g u) = c - u ^ 2 ∧
      g u ∈ Ioo y z ∧ 0 < deriv g u := fun u hu =>
    hQ u (by rw [sub_zero]; exact abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hgmono : StrictMonoOn g (Icc (-ρ) ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hQ' u hu).1.continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    exact (hQ' u (Ioo_subset_Icc_self hu)).2.2.2
  have hmemρ : ρ ∈ Icc (-ρ) ρ := ⟨by linarith, le_rfl⟩
  have hmemρ' : -ρ ∈ Icc (-ρ) ρ := ⟨le_rfl, by linarith⟩
  have hmem0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
  have hgl : g (-ρ) < x := hg0 ▸ hgmono hmemρ' hmem0 (by linarith)
  have hgr : x < g ρ := hg0 ▸ hgmono hmem0 hmemρ hρ
  have hyl : y < g (-ρ) := (hQ' _ hmemρ').2.2.1.1
  have hzr : g ρ < z := (hQ' _ hmemρ).2.2.1.2
  -- the three pieces
  have hleft : AnalyticAt ℝ (piece b y (g (-ρ))) c := by
    refine piece_analyticAt_below hyl.le (hbc.mono (Icc_subset_Icc le_rfl (by linarith)))
      fun s hs => (hP s (hwin s ⟨hs.1, by linarith [hs.2]⟩)).1
        (by linarith [hs.2] : s < x).ne
  have hright : AnalyticAt ℝ (piece b (g ρ) z) c := by
    refine piece_analyticAt_below hzr.le (hbc.mono (Icc_subset_Icc (by linarith) le_rfl))
      fun s hs => (hP s (hwin s ⟨by linarith [hs.1], hs.2⟩)).1
        (by linarith [hs.1] : x < s).ne'
  set M : ℝ → ℝ := fun t => ∫ u in -ρ..ρ, √(u ^ 2 + t) * deriv g u with hMdef
  have hmid : ∀ h, piece b (g (-ρ)) (g ρ) h = √2 * M (h - c) := by
    intro h
    have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := -ρ) (b := ρ) (f := g)
      (f' := deriv g) (g := fun s => √(2 * (h - b s)))
      (by rw [uIcc_of_le (by linarith)]
          exact fun u hu => (hQ' u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hu
        exact (hQ' u (Ioo_subset_Icc_self hu)).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (by rw [uIcc_of_le (by linarith)]
          exact fun u hu => (hQ' u hu).1.deriv.continuousAt.continuousWithinAt)
      (by
        rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le (by linarith)] at hu
        have hs := (hQ' u hu).2.2.1
        exact ((continuousAt_const.mul (continuousAt_const.sub
          (hP _ (hwin _ (Ioo_subset_Icc_self hs))).2.continuousAt)).sqrt).continuousWithinAt)
    rw [piece, ← hsub, hMdef, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [Function.comp_apply, (hQ' u hu).2.1]
    rw [show 2 * (h - (c - u ^ 2)) = 2 * (u ^ 2 + (h - c)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hmidG : HasLogGerm (piece b (g (-ρ)) (g ρ)) c :=
    (((hM ρ hρ hρρ₀).comp_sub c).const_mul √2).congr
      (Eventually.of_forall fun h => (hmid h).symm)
  have hsplit : ∀ h, piece b y z h =
      piece b y (g (-ρ)) h + piece b (g (-ρ)) (g ρ) h + piece b (g ρ) z h := by
    intro h
    have hyz : y ≤ z := by linarith
    have hb' : ContinuousOn b (uIcc y z) := by rwa [uIcc_of_le hyz]
    rw [piece_add (hb'.mono (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hyz]; exact ⟨by linarith, by linarith⟩)))
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩),
      piece_add hb' (by rw [uIcc_of_le hyz]; exact ⟨by linarith, by linarith⟩)]
  exact (((HasLogGerm.of_analyticAt hleft).add hmidG).add (HasLogGerm.of_analyticAt hright)).congr
    (Eventually.of_forall fun h => (hsplit h).symm)

/-! ### A generic sweep -/

private theorem mem_between' {x y z s δ : ℝ} (hy : |y - x| < δ) (hz : |z - x| < δ)
    (hs : s ∈ Icc y z) : |s - x| < δ := by
  rw [abs_lt] at *
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **The sweep.** A property of piece actions, closed under sums and pointwise equality and
true of the zero function, holds for `[α, β]` if it holds for small windows around every point:
arbitrary windows around points off the level `c`, two-sided windows around points on it. -/
theorem sweep {b : ℝ → ℝ} {α β c : ℝ} (Good : (ℝ → ℝ) → Prop) (hzero : Good fun _ => 0)
    (hadd : ∀ f g, Good f → Good g → Good fun h => f h + g h)
    (hext : ∀ f g, Good f → (∀ h, f h = g h) → Good g)
    (hαβ : α ≤ β) (hcont : ContinuousOn b (Icc α β)) (hα : b α ≠ c) (hβ : b β ≠ c)
    (hne : ∀ x ∈ Icc α β, b x ≠ c → ∃ δ > 0, (∀ s, |s - x| < δ → b s ≠ c) ∧
      ∀ y z, |y - x| < δ → |z - x| < δ → y ≤ z → Good (piece b y z))
    (heq : ∀ x ∈ Icc α β, b x = c → ∃ δ > 0, (∀ s ∈ Ioo (x - δ) (x + δ), s ≠ x → b s ≠ c) ∧
      ∀ y z, x - δ < y → y < x → x < z → z < x + δ → Good (piece b y z)) :
    Good (piece b α β) := by
  have hc : ∀ y z, α ≤ y → y ≤ z → z ≤ β → ContinuousOn b (uIcc y z) :=
    fun y z h1 h2 h3 => hcont.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)
  set S := {x | x ∈ Icc α β ∧ b x ≠ c ∧ Good (piece b α x)} with hS
  have hlo : α ∈ S := ⟨⟨le_rfl, hαβ⟩, hα, hext _ _ hzero fun h => by simp [piece]⟩
  have hSne : S.Nonempty := ⟨_, hlo⟩
  have hbdd : BddAbove S := ⟨β, fun x hx => hx.1.2⟩
  have hgrow : ∀ y z, y ∈ S → y ≤ z → z ≤ β → Good (piece b y z) → Good (piece b α z) := by
    intro y z hy hyz hz hg
    refine hext _ _ (hadd _ _ hy.2.2 hg) fun h => piece_add
      (hc _ _ le_rfl (hy.1.1.trans hyz) hz) ?_ h
    rw [uIcc_of_le (hy.1.1.trans hyz)]; exact ⟨hy.1.1, hyz⟩
  set x := sSup S with hx
  have hxlo : α ≤ x := le_csSup hbdd hlo
  have hxhi : x ≤ β := csSup_le hSne fun y hy => hy.1.2
  have hxI : x ∈ Icc α β := ⟨hxlo, hxhi⟩
  by_cases hbx : b x = c
  · exfalso
    obtain ⟨δ, hδ, hpunct, hgood⟩ := heq x hxI hbx
    have hxhi' : x < β := lt_of_le_of_ne hxhi fun h => hβ (h ▸ hbx)
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hSne (show x - δ < x by linarith)
    have hyx : y < x := lt_of_le_of_ne (le_csSup hbdd hyS) fun h => hyS.2.1 (h ▸ hbx)
    set z := min (x + δ / 2) β with hz
    have hxz : x < z := lt_min (by linarith) hxhi'
    have hzx : z < x + δ := by have := min_le_left (x + δ / 2) β; linarith
    have hzhi : z ≤ β := min_le_right _ _
    have hzS : z ∈ S := ⟨⟨by linarith, hzhi⟩, hpunct z ⟨by linarith, hzx⟩ hxz.ne',
      hgrow y z hyS (by linarith) hzhi (hgood y z hy hyx hxz hzx)⟩
    have := le_csSup hbdd hzS
    linarith
  · obtain ⟨δ, hδ, hne', hgood⟩ := hne x hxI hbx
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hSne (show x - δ < x by linarith)
    have hyx : y ≤ x := le_csSup hbdd hyS
    have hy' : |y - x| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hxhi with hxe | hxlt
    · have hyhi : y ≤ β := by rw [← hxe]; exact hyx
      have hhi : |β - x| < δ := by rw [← hxe, sub_self, abs_zero]; exact hδ
      exact hgrow y β hyS hyhi le_rfl (hgood y β hy' hhi hyhi)
    · exfalso
      set z := min (x + δ / 2) β with hz
      have hxz : x < z := lt_min (by linarith) hxlt
      have hzx : z < x + δ := by have := min_le_left (x + δ / 2) β; linarith
      have hzhi : z ≤ β := min_le_right _ _
      have hz' : |z - x| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hzS : z ∈ S := ⟨⟨by linarith, hzhi⟩, hne' z hz',
        hgrow y z hyS (by linarith) hzhi (hgood y z hy' hz' (by linarith))⟩
      have := le_csSup hbdd hzS
      linarith

/-- Near a point off the level `c`, every window is analytic at `c`. -/
theorem local_off_level {b : ℝ → ℝ} {c x : ℝ} (hb : AnalyticAt ℝ b x) (hbx : b x ≠ c) :
    ∃ δ > 0, (∀ s, |s - x| < δ → b s ≠ c) ∧
      ∀ y z, |y - x| < δ → |z - x| < δ → y ≤ z → AnalyticAt ℝ (piece b y z) c := by
  rcases lt_or_gt_of_ne hbx with hlt | hgt
  · obtain ⟨δ, hδ, hP⟩ := exists_ball (hb.eventually_analyticAt.and
      (hb.continuousAt.eventually (gt_mem_nhds hlt)))
    refine ⟨δ, hδ, fun s hs => (hP s hs).2.ne, fun y z hy hz hyz => ?_⟩
    exact piece_analyticAt_below hyz
      (fun s hs => (hP s (mem_between' hy hz hs)).1.continuousAt.continuousWithinAt)
      fun s hs => (hP s (mem_between' hy hz hs)).2
  · obtain ⟨δ, hδ, hP⟩ := exists_ball (hb.eventually_analyticAt.and
      (hb.continuousAt.eventually (lt_mem_nhds hgt)))
    refine ⟨δ, hδ, fun s hs => (hP s hs).2.ne', fun y z hy hz hyz => ?_⟩
    exact piece_analyticAt_above hyz
      (fun s hs => (hP s (mem_between' hy hz hs)).1.continuousAt.continuousWithinAt)
      fun s hs => (hP s (mem_between' hy hz hs)).2

/-- **Analytic pieces.** A piece whose points at height `c` are all regular crossings, with
ends off the level `c`, is analytic at `c`. -/
theorem piece_analyticAt_regular {b : ℝ → ℝ} {α β c : ℝ} (hαβ : α ≤ β)
    (han : ∀ x ∈ Icc α β, AnalyticAt ℝ b x) (hα : b α ≠ c) (hβ : b β ≠ c)
    (hreg : ∀ x ∈ Icc α β, b x = c → deriv b x ≠ 0) : AnalyticAt ℝ (piece b α β) c := by
  refine sweep (fun f => AnalyticAt ℝ f c) analyticAt_const (fun f g hf hg => hf.add hg)
    (fun f g hf hfg => hf.congr (Eventually.of_forall hfg)) hαβ
    (fun x hx => (han x hx).continuousAt.continuousWithinAt) hα hβ
    (fun x hx hbx => local_off_level (han x hx) hbx) fun x hx hbx => ?_
  obtain ⟨δ, hδ, hne, hgood⟩ := crossing_local (han x hx) (hreg x hx hbx)
  exact ⟨δ, hδ, fun s hs hsx => hbx ▸ hne s hs hsx,
    fun y z h1 h2 h3 h4 => hbx ▸ hgood y z h1 h2 h3 h4⟩

/-! ### Cells -/

/-- An analytic profile on `[lo, hi]`, equal to `H` at both ends and below `H` inside, with
minimum value `m`. The total action `J` and total sublevel length `L` are defined for it. -/
structure Profile where
  lo : ℝ
  hi : ℝ
  H : ℝ
  m : ℝ
  b : ℝ → ℝ
  lo_lt : lo < hi
  analytic : ∀ s ∈ Icc lo hi, AnalyticAt ℝ b s
  b_lo : b lo = H
  b_hi : b hi = H
  lt_H : ∀ s ∈ Ioo lo hi, b s < H
  m_le : ∀ s ∈ Icc lo hi, m ≤ b s
  m_attained : ∃ s ∈ Icc lo hi, b s = m

/-- A cell between two maxima of height `H` (case 1 of claim 36): a profile in which every
critical point above the minimum value `m` is a nondegenerate maximum (interior maximum heights
may repeat). -/
structure Cell extends Profile where
  crit : ∀ s ∈ Ioo lo hi, deriv b s = 0 → m < b s → deriv (deriv b) s < 0

namespace Profile

variable (C : Profile)

/-- Arclength on the cell. -/
def μ : Measure ℝ := volume.restrict (Icc C.lo C.hi)

instance : IsFiniteMeasure C.μ := by unfold μ; infer_instance

/-- The profile, extended by `H` outside the cell. -/
def B : ℝ → ℝ := (Icc C.lo C.hi).piecewise C.b fun _ => C.H

/-- The total action and the total sublevel length of the cell. -/
def J (h : ℝ) : ℝ := action C.μ C.B h

def L (h : ℝ) : ℝ := sublevelLength C.μ C.B h

theorem continuousOn_b : ContinuousOn C.b (Icc C.lo C.hi) := fun s hs =>
  (C.analytic s hs).continuousAt.continuousWithinAt

theorem measurable_B : Measurable C.B :=
  C.continuousOn_b.measurable_piecewise continuousOn_const measurableSet_Icc

theorem B_eq {s : ℝ} (hs : s ∈ Icc C.lo C.hi) : C.B s = C.b s := by
  simp only [B, piecewise_eq_of_mem _ _ _ hs]

theorem floor : ∀ᵐ s ∂C.μ, C.m ≤ C.B s := by
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
  rw [C.B_eq hs]; exact C.m_le s hs

theorem m_lt_H : C.m < C.H := by
  have hmid : (C.lo + C.hi) / 2 ∈ Ioo C.lo C.hi :=
    ⟨by linarith [C.lo_lt], by linarith [C.lo_lt]⟩
  exact (C.m_le _ (Ioo_subset_Icc_self hmid)).trans_lt (C.lt_H _ hmid)

theorem le_H {s : ℝ} (hs : s ∈ Icc C.lo C.hi) : C.b s ≤ C.H := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h, C.b_lo]
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · rw [h', C.b_hi]
  exact (C.lt_H s ⟨h, h'⟩).le

theorem J_eq_piece (h : ℝ) : C.J h = piece C.b C.lo C.hi h := by
  rw [piece_eq_action C.lo_lt.le, J, action, action, μ]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [C.B_eq hs]

/-! ### The germ of the total action at every height in `(m, H)` -/

private theorem mem_between {x y z s δ : ℝ} (hy : |y - x| < δ) (hz : |z - x| < δ)
    (hs : s ∈ Icc y z) : |s - x| < δ := by
  rw [abs_lt] at *
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Near a point off the level `c`, every window has a log germ at `c` (it is analytic). -/
private theorem local_ne {c x : ℝ} (hx : x ∈ Icc C.lo C.hi) (hbx : C.b x ≠ c) :
    ∃ δ > 0, (∀ s, |s - x| < δ → C.b s ≠ c) ∧
      ∀ y z, |y - x| < δ → |z - x| < δ → y ≤ z → HasLogGerm (piece C.b y z) c := by
  have hb := C.analytic x hx
  rcases lt_or_gt_of_ne hbx with hlt | hgt
  · obtain ⟨δ, hδ, hP⟩ := exists_ball (hb.eventually_analyticAt.and
      (hb.continuousAt.eventually (gt_mem_nhds hlt)))
    refine ⟨δ, hδ, fun s hs => (hP s hs).2.ne, fun y z hy hz hyz => ?_⟩
    exact HasLogGerm.of_analyticAt (piece_analyticAt_below hyz
      (fun s hs => (hP s (mem_between hy hz hs)).1.continuousAt.continuousWithinAt)
      fun s hs => (hP s (mem_between hy hz hs)).2)
  · obtain ⟨δ, hδ, hP⟩ := exists_ball (hb.eventually_analyticAt.and
      (hb.continuousAt.eventually (lt_mem_nhds hgt)))
    refine ⟨δ, hδ, fun s hs => (hP s hs).2.ne', fun y z hy hz hyz => ?_⟩
    exact HasLogGerm.of_analyticAt (piece_analyticAt_above hyz
      (fun s hs => (hP s (mem_between hy hz hs)).1.continuousAt.continuousWithinAt)
      fun s hs => (hP s (mem_between hy hz hs)).2)

end Profile

namespace Cell

variable (C : Cell)

/-- Near a point on the level `c ∈ (m, H)`: a regular crossing or a nondegenerate maximum. -/
private theorem local_eq {c x : ℝ} (hc : c ∈ Ioo C.m C.H) (hx : x ∈ Icc C.lo C.hi)
    (hbx : C.b x = c) :
    ∃ δ > 0, (∀ s ∈ Ioo (x - δ) (x + δ), s ≠ x → C.b s ≠ c) ∧
      ∀ y z, x - δ < y → y < x → x < z → z < x + δ → HasLogGerm (piece C.b y z) c := by
  have hb := C.analytic x hx
  have hxlo : C.lo < x := lt_of_le_of_ne hx.1 fun h => by
    rw [← h, C.b_lo] at hbx; exact hc.2.ne hbx.symm
  have hxhi : x < C.hi := lt_of_le_of_ne hx.2 fun h => by
    rw [h, C.b_hi] at hbx; exact hc.2.ne hbx.symm
  subst hbx
  by_cases hd : deriv C.b x = 0
  · obtain ⟨δ, hδ, hlt, hgood⟩ := max_local hb hd (C.crit x ⟨hxlo, hxhi⟩ hd hc.1)
    exact ⟨δ, hδ, fun s hs hsx => (hlt s hs hsx).ne, hgood⟩
  · obtain ⟨δ, hδ, hne, hgood⟩ := crossing_local hb hd
    exact ⟨δ, hδ, hne, fun y z h1 h2 h3 h4 => HasLogGerm.of_analyticAt (hgood y z h1 h2 h3 h4)⟩

/-- **The total action has an analytic-plus-log germ at every height of `(m, H)`.** A sweep
from `lo` to `hi`: the supremum of the good points cannot stop before `hi`. -/
theorem J_logGerm {c : ℝ} (hc : c ∈ Ioo C.m C.H) : HasLogGerm C.J c := by
  have hcH : c ≠ C.H := hc.2.ne
  have hcont : ∀ y z, C.lo ≤ y → y ≤ z → z ≤ C.hi → ContinuousOn C.b (uIcc y z) :=
    fun y z h1 h2 h3 => C.continuousOn_b.mono (by
      rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)
  set S := {x | x ∈ Icc C.lo C.hi ∧ C.b x ≠ c ∧ HasLogGerm (piece C.b C.lo x) c} with hS
  have hlo : C.lo ∈ S := by
    refine ⟨⟨le_rfl, C.lo_lt.le⟩, by rw [C.b_lo]; exact hcH.symm, ?_⟩
    refine HasLogGerm.of_analyticAt ((analyticAt_const (v := (0 : ℝ))).congr
      (Eventually.of_forall fun h => ?_))
    simp [piece]
  have hne : S.Nonempty := ⟨_, hlo⟩
  have hbdd : BddAbove S := ⟨C.hi, fun x hx => hx.1.2⟩
  have hext : ∀ y z, y ∈ S → y ≤ z → z ≤ C.hi → HasLogGerm (piece C.b y z) c →
      HasLogGerm (piece C.b C.lo z) c := by
    intro y z hy hyz hz hg
    refine (hy.2.2.add hg).congr (Eventually.of_forall fun h => piece_add
      (hcont _ _ le_rfl (hy.1.1.trans hyz) hz) ?_ h)
    rw [uIcc_of_le (hy.1.1.trans hyz)]; exact ⟨hy.1.1, hyz⟩
  set x := sSup S with hx
  have hxlo : C.lo ≤ x := le_csSup hbdd hlo
  have hxhi : x ≤ C.hi := csSup_le hne fun y hy => hy.1.2
  have hxI : x ∈ Icc C.lo C.hi := ⟨hxlo, hxhi⟩
  by_cases hbx : C.b x = c
  · exfalso
    obtain ⟨δ, hδ, hpunct, hgood⟩ := C.local_eq hc hxI hbx
    have hxhi' : x < C.hi := lt_of_le_of_ne hxhi fun h => by
      rw [h, C.b_hi] at hbx; exact hcH hbx.symm
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne (show x - δ < x by linarith)
    have hyx : y < x := lt_of_le_of_ne (le_csSup hbdd hyS) fun h => hyS.2.1 (h ▸ hbx)
    set z := min (x + δ / 2) C.hi with hz
    have hxz : x < z := lt_min (by linarith) hxhi'
    have hzx : z < x + δ := by have := min_le_left (x + δ / 2) C.hi; linarith
    have hzhi : z ≤ C.hi := min_le_right _ _
    have hzS : z ∈ S := ⟨⟨by linarith, hzhi⟩, hpunct z ⟨by linarith, hzx⟩ hxz.ne',
      hext y z hyS (by linarith) hzhi (hgood y z hy hyx hxz hzx)⟩
    have := le_csSup hbdd hzS
    linarith
  · obtain ⟨δ, hδ, hne', hgood⟩ := C.local_ne hxI hbx
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne (show x - δ < x by linarith)
    have hyx : y ≤ x := le_csSup hbdd hyS
    have hy' : |y - x| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hxhi with hxe | hxlt
    · have hyhi : y ≤ C.hi := by rw [← hxe]; exact hyx
      have hhi : |C.hi - x| < δ := by rw [← hxe, sub_self, abs_zero]; exact hδ
      exact (hext y C.hi hyS hyhi le_rfl (hgood y C.hi hy' hhi hyhi)).congr
        (Eventually.of_forall fun h => (C.J_eq_piece h).symm)
    · exfalso
      set z := min (x + δ / 2) C.hi with hz
      have hxz : x < z := lt_min (by linarith) hxlt
      have hzx : z < x + δ := by have := min_le_left (x + δ / 2) C.hi; linarith
      have hzhi : z ≤ C.hi := min_le_right _ _
      have hz' : |z - x| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hzS : z ∈ S := ⟨⟨by linarith, hzhi⟩, hne' z hz',
        hext y z hyS (by linarith) hzhi (hgood y z hy' hz' (by linarith))⟩
      have := le_csSup hbdd hzS
      linarith

end Cell

namespace Profile

variable (C : Profile)

/-! ### Continuity, positivity and the total length -/

theorem J_continuousAt (h₀ : ℝ) : ContinuousAt C.J h₀ := by
  refine continuousAt_of_dominated (bound := fun _ => √(2 * (h₀ + 1 - C.m)))
    (Eventually.of_forall fun h => (by fun_prop : Continuous fun x : ℝ =>
      √(2 * (h - x))).comp_aestronglyMeasurable C.measurable_B.aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun s => by fun_prop)
  filter_upwards [Ioo_mem_nhds (show h₀ - 1 < h₀ by linarith) (show h₀ < h₀ + 1 by linarith)]
    with h hh
  filter_upwards [C.floor] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith [hh.2])

theorem J_eq_zero {h : ℝ} (hh : h ≤ C.m) : C.J h = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [C.floor] with s hs
  exact Real.sqrt_eq_zero'.mpr (by linarith)

theorem J_pos {h : ℝ} (hh : C.m < h) : 0 < C.J h := by
  obtain ⟨s₀, hs₀, hbs₀⟩ := C.m_attained
  have hs₀' : s₀ ∈ Ioo C.lo C.hi := by
    refine ⟨lt_of_le_of_ne hs₀.1 fun h => ?_, lt_of_le_of_ne hs₀.2 fun h => ?_⟩
    · rw [← h, C.b_lo] at hbs₀; linarith [C.m_lt_H]
    · rw [h, C.b_hi] at hbs₀; linarith [C.m_lt_H]
  have hint : Integrable (fun s => √(2 * (h - C.B s))) C.μ := by
    refine (integrable_const √(2 * (h - C.m))).mono' ((by fun_prop : Continuous fun s =>
      √(2 * (h - s))).comp_aestronglyMeasurable C.measurable_B.aestronglyMeasurable) ?_
    filter_upwards [C.floor] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  refine (integral_pos_iff_support_of_nonneg (fun s => Real.sqrt_nonneg _) hint).mpr ?_
  have hev : ∀ᶠ s in 𝓝 s₀, C.b s < h ∧ s ∈ Ioo C.lo C.hi :=
    ((C.analytic s₀ hs₀).continuousAt.eventually (gt_mem_nhds (by rw [hbs₀]; exact hh))).and
      (Ioo_mem_nhds hs₀'.1 hs₀'.2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : Ioo (s₀ - ε) (s₀ + ε) ⊆ Function.support (fun s => √(2 * (h - C.B s))) ∩
      Icc C.lo C.hi := by
    intro s hs
    have hd : dist s s₀ < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨h1, h2⟩ := hball hd
    refine ⟨?_, Ioo_subset_Icc_self h2⟩
    rw [Function.mem_support, C.B_eq (Ioo_subset_Icc_self h2)]
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  calc (0 : ENNReal) < volume (Ioo (s₀ - ε) (s₀ + ε)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    _ ≤ _ := by rw [μ, Measure.restrict_apply' measurableSet_Icc]; exact measure_mono hsub

theorem L_eq_zero {h : ℝ} (hh : h < C.m) : C.L h = 0 := by
  rw [L, sublevelLength, μ, measureReal_restrict_apply
    (measurableSet_le C.measurable_B measurable_const)]
  convert measureReal_empty (μ := volume)
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hs hs'
  rw [C.B_eq hs'] at hs
  linarith [C.m_le s hs']

theorem L_eq_total {h : ℝ} (hh : C.H ≤ h) : C.L h = C.hi - C.lo := by
  rw [L, sublevelLength, μ, measureReal_restrict_apply
    (measurableSet_le C.measurable_B measurable_const)]
  rw [show {s | C.B s ≤ h} ∩ Icc C.lo C.hi = Icc C.lo C.hi from
    inter_eq_right.mpr fun s hs => by
      change C.B s ≤ h; rw [C.B_eq hs]; exact (C.le_H hs).trans hh,
    Real.volume_real_Icc_of_le C.lo_lt.le]

/-- Heights approaching `H` from below. -/
def hseq (n : ℕ) : ℝ := C.H - (C.H - C.m) / (n + 2)

theorem hseq_mem (n : ℕ) : C.hseq n ∈ Ico C.m C.H := by
  have h1 : 0 < C.H - C.m := by linarith [C.m_lt_H]
  have h2 : (C.H - C.m) / (n + 2) ≤ C.H - C.m :=
    div_le_self h1.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  exact ⟨by unfold hseq; linarith, by unfold hseq; linarith [div_pos h1 (by positivity :
    (0 : ℝ) < n + 2)]⟩

theorem L_tendsto_total : Tendsto (fun n => C.L (C.hseq n)) atTop (𝓝 (C.hi - C.lo)) := by
  have h1 : 0 < C.H - C.m := by linarith [C.m_lt_H]
  set E : ℕ → Set ℝ := fun n => {s | C.B s ≤ C.hseq n} with hE
  have hmono : Monotone E := by
    intro i j hij s hs
    change C.B s ≤ C.hseq j
    refine le_trans (hs : C.B s ≤ C.hseq i) ?_
    unfold hseq
    have : (i : ℝ) + 2 ≤ j + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    linarith [div_le_div_of_nonneg_left h1.le (by positivity) this]
  have hU : C.μ (⋃ n, E n) = C.μ univ := by
    refine measure_congr (ae_eq_univ.mpr ?_)
    rw [μ, Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null (t := {C.lo, C.hi}) ?_ (Finite.measure_zero (by simp) _)
    rintro s ⟨hs, hs'⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hlt : C.b s < C.H := C.lt_H s ⟨lt_of_le_of_ne hs'.1 (Ne.symm hne.1),
      lt_of_le_of_ne hs'.2 hne.2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((C.H - C.m) / (C.H - C.b s))
    refine hs (mem_iUnion.mpr ⟨n, ?_⟩)
    change C.B s ≤ C.hseq n
    rw [C.B_eq hs']
    unfold hseq
    have hpos : 0 < C.H - C.b s := by linarith
    rw [div_lt_iff₀ hpos] at hn
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith
  have ht := tendsto_measure_iUnion_atTop (μ := C.μ) hmono
  rw [hU] at ht
  have htot : (C.μ univ).toReal = C.hi - C.lo := by
    rw [μ, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [C.lo_lt])]
  rw [← htot]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end Profile

/-! ### Descent and the theorem -/

open Profile

/-- **Descent.** Equality of total actions just below the common top `H` propagates down to
`max m₁ m₂`: at the infimum of the heights above which the actions agree, the germ continuation
`HasLogGerm.eventuallyEq_left` and continuity push the agreement further down. -/
theorem J_eq_of_top (C₁ C₂ : Cell) (hH : C₁.H = C₂.H)
    (htop : ∀ᶠ h in 𝓝[<] C₁.H, C₁.J h = C₂.J h) :
    ∀ h ∈ Ioo (max C₁.m C₂.m) C₁.H, C₁.J h = C₂.J h := by
  set a₀ := max C₁.m C₂.m with ha₀
  have ha₀H : a₀ < C₁.H := max_lt C₁.m_lt_H (hH ▸ C₂.m_lt_H)
  set T := {a | a₀ ≤ a ∧ ∀ h ∈ Ioo a C₁.H, C₁.J h = C₂.J h} with hT
  have hHT : C₁.H ∈ T := ⟨ha₀H.le, fun h hh => absurd hh.2 (not_lt.mpr hh.1.le)⟩
  have hTne : T.Nonempty := ⟨_, hHT⟩
  have hbdd : BddBelow T := ⟨a₀, fun a ha => ha.1⟩
  set a := sInf T with ha
  have ha₀a : a₀ ≤ a := le_csInf hTne fun b hb => hb.1
  have haH : a ≤ C₁.H := csInf_le hbdd hHT
  have haT : ∀ h ∈ Ioo a C₁.H, C₁.J h = C₂.J h := by
    intro h hh
    obtain ⟨b, hbT, hb⟩ := exists_lt_of_csInf_lt hTne hh.1
    exact hbT.2 h ⟨hb, hh.2⟩
  rcases eq_or_lt_of_le ha₀a with he | hlt
  · rw [he]; exact haT
  exfalso
  rcases eq_or_lt_of_le haH with haH' | haH'
  · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp htop
    have hmT : max l a₀ ∈ T :=
      ⟨le_max_right _ _, fun h hh => hsub ⟨(le_max_left _ _).trans_lt hh.1, hh.2⟩⟩
    have h1 := csInf_le hbdd hmT
    have h2 : max l a₀ < C₁.H := max_lt hl ha₀H
    linarith
  · have hm1 : C₁.m < a := (le_max_left _ _).trans_lt hlt
    have hm2 : C₂.m < a := (le_max_right _ _).trans_lt hlt
    have g1 := C₁.J_logGerm ⟨hm1, haH'⟩
    have g2 := C₂.J_logGerm ⟨hm2, hH ▸ haH'⟩
    have hright : ∀ᶠ h in 𝓝[>] a, C₁.J h = C₂.J h := by
      filter_upwards [Ioo_mem_nhdsGT haH'] with h hh using haT h hh
    have hleft := g1.eventuallyEq_left g2 hright
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hleft
    have hat : C₁.J a = C₂.J a := by
      have h1 := (C₁.J_continuousAt a).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
      have h2 := (C₂.J_continuousAt a).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
      exact tendsto_nhds_unique (h1.congr' hright) h2
    have hmT : max l a₀ ∈ T := by
      refine ⟨le_max_right _ _, fun h hh => ?_⟩
      rcases lt_trichotomy h a with h1 | h1 | h1
      · exact hsub ⟨(le_max_left _ _).trans_lt hh.1, h1⟩
      · rw [h1]; exact hat
      · exact haT h ⟨h1, hh.2⟩
    have h1 := csInf_le hbdd hmT
    have h2 : max l a₀ < a := max_lt hl hlt
    linarith

private theorem floors_differ (C₁ C₂ : Profile) (hH : C₁.H = C₂.H) (hlt : C₁.m < C₂.m)
    (heq : ∀ h ∈ Ioo C₂.m C₁.H, C₁.J h = C₂.J h) : False := by
  have hm2 : C₂.m < C₁.H := hH ▸ C₂.m_lt_H
  have hev : C₁.J =ᶠ[𝓝[>] C₂.m] C₂.J := by
    filter_upwards [Ioo_mem_nhdsGT hm2] with h hh using heq h hh
  have h1 := (C₁.J_continuousAt C₂.m).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi C₂.m))
  have h2 := (C₂.J_continuousAt C₂.m).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi C₂.m))
  have := tendsto_nhds_unique (h1.congr' hev) h2
  rw [C₂.J_eq_zero le_rfl] at this
  exact (C₁.J_pos hlt).ne' this

/-- **From equal actions above the floors to equal minima, lengths and actions.** -/
theorem Profile.conclude (C₁ C₂ : Profile) (hH : C₁.H = C₂.H)
    (heq : ∀ h ∈ Ioo (max C₁.m C₂.m) C₁.H, C₁.J h = C₂.J h) :
    C₁.m = C₂.m ∧ (∀ h, C₁.L h = C₂.L h) ∧ ∀ h, C₁.J h = C₂.J h := by
  have hm : C₁.m = C₂.m := by
    rcases lt_trichotomy C₁.m C₂.m with h | h | h
    · exact (floors_differ C₁ C₂ hH h fun x hx => heq x (by rwa [max_eq_right h.le])).elim
    · exact h
    · refine (floors_differ C₂ C₁ hH.symm h fun x hx => (heq x ?_).symm).elim
      rw [max_eq_left h.le]; rwa [← hH] at hx
  have hfl2 : ∀ᵐ s ∂C₂.μ, C₁.m ≤ C₂.B s := hm ▸ C₂.floor
  have hbelow : ∀ b ∈ Ico C₁.m C₁.H, C₁.L b = C₂.L b :=
    MirrorSublevelInverse.sublevels_eq_of_actions C₁.μ C₂.μ C₁.measurable_B C₂.measurable_B
      C₁.floor hfl2 fun t ht => heq t (by rwa [← hm, max_self])
  have hL : ∀ h, C₁.L h = C₂.L h := by
    intro h
    rcases lt_or_ge h C₁.m with h1 | h1
    · rw [C₁.L_eq_zero h1, C₂.L_eq_zero (hm ▸ h1)]
    rcases lt_or_ge h C₁.H with h2 | h2
    · exact hbelow h ⟨h1, h2⟩
    rw [C₁.L_eq_total h2, C₂.L_eq_total (hH ▸ h2)]
    have hs_eq : ∀ n, C₁.hseq n = C₂.hseq n := fun n => by
      unfold Profile.hseq; rw [hm, hH]
    refine tendsto_nhds_unique C₁.L_tendsto_total ?_
    refine C₂.L_tendsto_total.congr fun n => ?_
    rw [← hs_eq n]
    exact (hbelow _ (C₁.hseq_mem n)).symm
  refine ⟨hm, hL, fun h => ?_⟩
  rcases le_or_gt h C₁.m with h1 | h1
  · rw [C₁.J_eq_zero h1, C₂.J_eq_zero (hm ▸ h1)]
  rw [J, J, AbelWell.action_eq_abel C₁.μ C₁.measurable_B.aemeasurable C₁.floor h1.le,
    AbelWell.action_eq_abel C₂.μ C₂.measurable_B.aemeasurable hfl2 h1.le]
  change AbelWell.A C₁.m C₁.L h / √2 = AbelWell.A C₁.m C₂.L h / √2
  rw [show C₁.L = C₂.L from funext hL]

/-- **Multiple-well continuation, case 1** (claim 36). Two cells with the same top `H`, each
with all its minima at one value and only nondegenerate maxima above it, whose total actions
agree just below `H`, have the same minimum value, the same total sublevel length at every
height, and the same total action at every height. -/
theorem multi_well_case_one (C₁ C₂ : Cell) (hH : C₁.H = C₂.H)
    (htop : ∀ᶠ h in 𝓝[<] C₁.H, C₁.J h = C₂.J h) :
    C₁.m = C₂.m ∧ (∀ h, C₁.L h = C₂.L h) ∧ ∀ h, C₁.J h = C₂.J h :=
  Profile.conclude C₁.toProfile C₂.toProfile hH (J_eq_of_top C₁ C₂ hH htop)

end PlasmaLean.Kinetic.MultiWell
