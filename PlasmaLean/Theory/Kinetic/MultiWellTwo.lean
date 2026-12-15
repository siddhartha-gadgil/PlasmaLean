/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MultiWellCells

/-!
# The multiple-well continuation, case 2 (Q-37(b), claim 36, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "A multiple-well result", p. 20,
case 2: interior critical values pairwise distinct within each cell, unequal minima allowed.
"Descend from above. Between consecutive events, track the lengths of all interior connected
components of `{b > h}` ... Maintain equality of these lengths for corresponding components,
together with equality of the total action."

The source compares two *sufficiently close* cells, for which "the order along the interval, the
ordering by height, and the types of all critical points agree". Here that conclusion is the
hypothesis `Similar`: same number of critical points, same top `H`, and the same height order of
the critical values. Nothing is assumed about the sizes of the critical values.

* `Cell2.IP a d h`: `(σ a h, σ d h)` is an interior component of `{b > h}` (left end on the
  rising segment `a`, right end on the falling segment `d`, every minimum in between above `h`);
  `Cell2.comp a d h = σ d h − σ a h` is its length.
* `Desc C₁ C₂ y`: critical values above `y` agree, and on `(y, H)` the total actions and the
  lengths of corresponding interior components agree.
* `no_lone_max`, `no_lone_min`: **the first arriving height is shared** (a lone maximum has a
  logarithmic term, a lone minimum a square-root term in an incident component length).
* `max_event`: at a shared maximum the logarithmic germ gives the even coefficients of `g'`,
  hence equal windows and equal newborn components.
* `min_oddPart`, `min_event`: at a shared minimum an incident interior component gives the odd
  coefficients of `g`, hence equal windows and equal merged components.
* `step`, `descent`: the descent to `max m₁ m₂`.
* `multi_well_case_two`: **equal minima, total sublevel lengths and total actions at every
  height.**

Not formalized: the source's derivation of `Similar` for nearby cells of a `C²`-continuous
connected family (stability of nondegenerate critical points under `C²` perturbation), and the
final "locally constant relation on a connected family" step.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace PlasmaLean.Kinetic.MultiWell

/-! ### Filters -/

theorem eventually_of_sides {P : ℝ → Prop} {y : ℝ} (hl : ∀ᶠ h in 𝓝[<] y, P h)
    (hy : P y) (hr : ∀ᶠ h in 𝓝[>] y, P h) : ∀ᶠ h in 𝓝 y, P h := by
  obtain ⟨l, hl', hsl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨u, hu', hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  filter_upwards [Ioo_mem_nhds hl' hu'] with h hh
  rcases lt_trichotomy h y with h1 | rfl | h1
  · exact hsl ⟨hh.1, h1⟩
  · exact hy
  · exact hsu ⟨h1, hh.2⟩

theorem analytic_zero_of_right {F : ℝ → ℝ} {y : ℝ} (hF : AnalyticAt ℝ F y)
    (h : ∀ᶠ x in 𝓝[>] y, F x = 0) : ∀ᶠ x in 𝓝 y, F x = 0 :=
  hF.frequently_zero_iff_eventually_zero.mp
    (h.frequently.filter_mono (nhdsWithin_mono _ fun _ (hx : y < _) => hx.ne'))

theorem tendsto_sub_right (y : ℝ) : Tendsto (fun h => h - y) (𝓝[>] y) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun h => h - y) (𝓝 y) (𝓝 (y - y)) :=
      (continuous_sub_right y).tendsto y
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : y < h)
    exact sub_pos.mpr hh

theorem tendsto_sub_left (y : ℝ) : Tendsto (fun h => y - h) (𝓝[<] y) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun h => y - h) (𝓝 y) (𝓝 (y - y)) :=
      (continuous_sub_left y).tendsto y
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h < y)
    exact sub_pos.mpr hh

theorem tendsto_sqrt_right : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
  have := Real.continuous_sqrt.tendsto 0
  rw [Real.sqrt_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem analyticAt_shift {f : ℝ → ℝ} {y : ℝ} (hf : AnalyticAt ℝ f y) :
    AnalyticAt ℝ (fun t => f (y + t)) 0 :=
  hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)

namespace Cell2

variable (C : Cell2)

/-! ### Interior components -/

/-- `(σ a h, σ d h)` is an interior component of `{b > h}`. -/
def IP (a d : ℕ) (h : ℝ) : Prop :=
  a % 2 = 1 ∧ d % 2 = 0 ∧ a < d ∧ d < C.k ∧ C.v a < h ∧ h < C.v (a + 1) ∧ h < C.v d ∧
    C.v (d + 1) < h ∧ ∀ r, a < r → r < d → r % 2 = 1 → h < C.v r

/-- The strict comparison pattern of an interior component at the height `y`, ignoring the
index `j`. -/
def SP (j a d : ℕ) (y : ℝ) : Prop :=
  a % 2 = 1 ∧ d % 2 = 0 ∧ a < d ∧ d < C.k ∧ C.v a < y ∧ y < C.v (a + 1) ∧ y < C.v d ∧
    C.v (d + 1) < y ∧ ∀ r, a < r → r < d → r % 2 = 1 → r ≠ j → y < C.v r

/-- The length of the interior component with ends on the segments `a` and `d`. -/
def comp (a d : ℕ) (h : ℝ) : ℝ := C.σ d h - C.σ a h

/-- `h` is on the same side as `y` of every critical value off the level `y`. -/
def Near (y h : ℝ) : Prop :=
  ∀ i ≤ C.k + 1, (C.v i < y → C.v i < h) ∧ (y < C.v i → h < C.v i)

/-- Only the index `j` can have the critical value `y`. -/
def Away (j : ℕ) (y : ℝ) : Prop := ∀ i, 1 ≤ i → i ≤ C.k → i ≠ j → C.v i ≠ y

theorem eventually_near (y : ℝ) : ∀ᶠ h in 𝓝 y, C.Near y h := C.eventually_sides y

variable {C}

theorem Near.lt_iff {y h : ℝ} (hN : C.Near y h) {i : ℕ} (hi : i ≤ C.k + 1)
    (hne : C.v i ≠ y) : C.v i < h ↔ C.v i < y := by
  refine ⟨fun hlt => ?_, (hN i hi).1⟩
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h1
  · exact absurd hlt (not_lt.mpr ((hN i hi).2 h1).le)

theorem Near.gt_iff {y h : ℝ} (hN : C.Near y h) {i : ℕ} (hi : i ≤ C.k + 1)
    (hne : C.v i ≠ y) : h < C.v i ↔ y < C.v i := by
  refine ⟨fun hlt => ?_, (hN i hi).2⟩
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact absurd hlt (not_lt.mpr ((hN i hi).1 h1).le)
  · exact h1

theorem Away.ne {j : ℕ} {y : ℝ} (hA : C.Away j y) (hyH : y < C.H) {i : ℕ} (hi : i ≤ C.k + 1)
    (hij : i ≠ j) : C.v i ≠ y := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [C.v_zero]; exact hyH.ne'
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [C.v_last]; exact hyH.ne'
  exact hA i hpos (by omega) hij

theorem away_of_eq {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ C.k) : C.Away j (C.v j) :=
  fun _ hi1 hik hij hv => hij (C.v_inj hi1 hik hj1 hjk hv)

theorem IP.bounds {a d : ℕ} {h : ℝ} (hIP : C.IP a d h) : a < C.k ∧ d < C.k :=
  ⟨hIP.2.2.1.trans hIP.2.2.2.1, hIP.2.2.2.1⟩

theorem IP.toSP {j a d : ℕ} {y h : ℝ} (hIP : C.IP a d h) (hN : C.Near y h) (hA : C.Away j y)
    (hyH : y < C.H) (ha : a ≠ j) (ha1 : a + 1 ≠ j) (hd : d ≠ j) (hd1 : d + 1 ≠ j) :
    C.SP j a d y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hIP
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, fun r hr1 hr2 hr3 hrj => ?_⟩
  · exact (hN.lt_iff (by omega) (hA.ne hyH (by omega) ha)).mp h5
  · exact (hN.gt_iff (by omega) (hA.ne hyH (by omega) ha1)).mp h6
  · exact (hN.gt_iff (by omega) (hA.ne hyH (by omega) hd)).mp h7
  · exact (hN.lt_iff (by omega) (hA.ne hyH (by omega) hd1)).mp h8
  · exact (hN.gt_iff (by omega) (hA.ne hyH (by omega) hrj)).mp (h9 r hr1 hr2 hr3)

theorem SP.toIP {j a d : ℕ} {y h : ℝ} (hSP : C.SP j a d y) (hN : C.Near y h)
    (hj : a < j → j < d → j % 2 = 1 → h < C.v j) : C.IP a d h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hSP
  refine ⟨h1, h2, h3, h4, (hN a (by omega)).1 h5, (hN _ (by omega)).2 h6, (hN d (by omega)).2 h7,
    (hN _ (by omega)).1 h8, fun r hr1 hr2 hr3 => ?_⟩
  by_cases hrj : r = j
  · subst hrj; exact hj hr1 hr2 hr3
  · exact (hN r (by omega)).2 (h9 r hr1 hr2 hr3 hrj)

theorem σ_analyticAt_inc {i : ℕ} (hi : i ≤ C.k) {y : ℝ} (h1 : C.v i < y)
    (h2 : y < C.v (i + 1)) : AnalyticAt ℝ (C.σ i) y :=
  C.σ_analyticAt hi (by rw [uIcc_of_le (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩) h1.ne' h2.ne

theorem σ_analyticAt_dec {i : ℕ} (hi : i ≤ C.k) {y : ℝ} (h1 : C.v (i + 1) < y)
    (h2 : y < C.v i) : AnalyticAt ℝ (C.σ i) y :=
  C.σ_analyticAt hi (by rw [uIcc_of_ge (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩) h2.ne h1.ne'

theorem SP.comp_analyticAt {j a d : ℕ} {y : ℝ} (hSP : C.SP j a d y) :
    AnalyticAt ℝ (C.comp a d) y := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := hSP
  exact (C.σ_analyticAt_dec (by omega) h8 h7).sub (C.σ_analyticAt_inc (by omega) h5 h6)

/-- A merged component splits above a minimum: its left part. -/
theorem SP.split_left {j a d : ℕ} {h : ℝ} (hSP : C.SP j a d (C.v j)) (haj : a < j)
    (hjd : j < d) (hjo : j % 2 = 1) (hN : C.Near (C.v j) h) (hh : C.v j < h) :
    C.IP a (j - 1) h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hSP
  have hj1 : j - 1 + 1 = j := by omega
  have hlt : C.v j < C.v (j - 1) := by
    have := C.v_succ_lt (i := j - 1) (by omega) (Nat.even_iff.mpr (by omega))
    rwa [hj1] at this
  refine ⟨h1, by omega, by omega, by omega, (hN a (by omega)).1 h5, (hN _ (by omega)).2 h6,
    (hN _ (by omega)).2 hlt, by rw [hj1]; exact hh, fun r hr1 hr2 hr3 => ?_⟩
  exact (hN r (by omega)).2 (h9 r hr1 (by omega) hr3 (by omega))

/-- A merged component splits above a minimum: its right part. -/
theorem SP.split_right {j a d : ℕ} {h : ℝ} (hSP : C.SP j a d (C.v j)) (haj : a < j)
    (hjd : j < d) (hjo : j % 2 = 1) (hN : C.Near (C.v j) h) (hh : C.v j < h) :
    C.IP j d h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hSP
  have hlt : C.v j < C.v (j + 1) := C.v_lt_succ (by omega) (Nat.odd_iff.mpr hjo)
  refine ⟨hjo, h2, hjd, h4, hh, (hN _ (by omega)).2 hlt, (hN d (by omega)).2 h7,
    (hN _ (by omega)).1 h8, fun r hr1 hr2 hr3 => ?_⟩
  exact (hN r (by omega)).2 (h9 r (by omega) hr2 hr3 (by omega))

/-! ### An interior component incident to a minimum -/

/-- **Incident interior components.** At a minimum that is not the lowest, an interior
component of `{b > h}` ends at it, for heights just above. -/
theorem exists_incident {j : ℕ} (hjk : j ≤ C.k) (hjo : j % 2 = 1)
    (hlow : ∃ r ≤ C.k, r % 2 = 1 ∧ r ≠ j ∧ C.v r < C.v j) :
    ∃ a d, (d + 1 = j ∨ a = j) ∧ ∀ᶠ h in 𝓝[>] (C.v j), C.IP a d h := by
  obtain ⟨r, hrk, hro, hrj, hrv⟩ := hlow
  have hev : ∀ᶠ h in 𝓝[>] (C.v j), C.Near (C.v j) h ∧ C.v j < h :=
    ((C.eventually_near _).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hgt : ∀ r', 1 ≤ r' → r' ≤ C.k → r' ≠ j → ¬C.v r' < C.v j → C.v j < C.v r' :=
    fun r' h1 h2 h3 h4 => lt_of_le_of_ne (not_lt.mp h4) fun e =>
      h3 (C.v_inj h1 h2 (by omega) hjk e.symm)
  rcases lt_or_gt_of_ne hrj with hlt | hlt
  · -- the component to the left
    set P : ℕ → Prop := fun r => r % 2 = 1 ∧ C.v r < C.v j with hP
    set a := Nat.findGreatest P (j - 1) with ha
    have hPa : P a := Nat.findGreatest_spec (P := P) (m := r) (by omega) ⟨hro, hrv⟩
    have hale : a ≤ j - 1 := Nat.findGreatest_le _
    have hgreat : ∀ r', a < r' → r' ≤ j - 1 → ¬P r' := fun r' h1 h2 =>
      Nat.findGreatest_is_greatest h1 h2
    have hao : a % 2 = 1 := hPa.1
    have hj1 : j - 1 + 1 = j := by omega
    refine ⟨a, j - 1, Or.inl hj1, ?_⟩
    filter_upwards [hev] with h ⟨hN, hh⟩
    have hv1 : C.v j < C.v (a + 1) := by
      have h1 := C.v_succ_lt (i := a + 1) (by omega) (Nat.even_iff.mpr (by omega))
      rcases eq_or_lt_of_le (show a + 2 ≤ j by omega) with he | hl
      · rw [show a + 1 + 1 = j by omega] at h1; exact h1
      · have := hgt (a + 2) (by omega) (by omega) (by omega)
          fun hc => hgreat (a + 2) (by omega) (by omega) ⟨by omega, hc⟩
        exact this.trans h1
    have hv2 : C.v j < C.v (j - 1) := by
      have := C.v_succ_lt (i := j - 1) (by omega) (Nat.even_iff.mpr (by omega))
      rwa [hj1] at this
    refine ⟨hao, by omega, by omega, by omega, hPa.2.trans hh, (hN _ (by omega)).2 hv1,
      (hN _ (by omega)).2 hv2, by rw [hj1]; exact hh, fun r' hr1 hr2 hr3 => ?_⟩
    exact (hN r' (by omega)).2 (hgt r' (by omega) (by omega) (by omega)
      fun hc => hgreat r' hr1 (by omega) ⟨hr3, hc⟩)
  · -- the component to the right
    have hex : ∃ r', j < r' ∧ r' ≤ C.k ∧ r' % 2 = 1 ∧ C.v r' < C.v j :=
      ⟨r, hlt, hrk, hro, hrv⟩
    classical
    set d' := Nat.find hex with hd'
    obtain ⟨hd1, hd2, hd3, hd4⟩ := Nat.find_spec hex
    have hmin : ∀ r', r' < d' → ¬(j < r' ∧ r' ≤ C.k ∧ r' % 2 = 1 ∧ C.v r' < C.v j) :=
      fun r' h => Nat.find_min hex h
    have hj1 : d' - 1 + 1 = d' := by omega
    refine ⟨j, d' - 1, Or.inr rfl, ?_⟩
    filter_upwards [hev] with h ⟨hN, hh⟩
    have hv1 : C.v j < C.v (j + 1) := C.v_lt_succ hjk (Nat.odd_iff.mpr hjo)
    have hv2 : C.v j < C.v (d' - 1) := by
      have h1 := C.v_lt_succ (i := d' - 2) (by omega) (Nat.odd_iff.mpr (by omega))
      rw [show d' - 2 + 1 = d' - 1 by omega] at h1
      rcases eq_or_lt_of_le (show j ≤ d' - 2 by omega) with he | hl
      · rw [← he] at h1; exact h1
      · have := hgt (d' - 2) (by omega) (by omega) (by omega)
          fun hc => hmin (d' - 2) (by omega) ⟨hl, by omega, by omega, hc⟩
        exact this.trans h1
    refine ⟨hjo, by omega, by omega, by omega, hh, (hN _ (by omega)).2 hv1,
      (hN _ (by omega)).2 hv2, by rw [hj1]; exact hd4.trans hh, fun r' hr1 hr2 hr3 => ?_⟩
    exact (hN r' (by omega)).2 (hgt r' (by omega) (by omega) (by omega)
      fun hc => hmin r' (by omega) ⟨hr1, by omega, hr3, hc⟩)

/-! ### Windows -/

namespace MorseData

variable {j : ℕ} {κ : ℝ} (D : C.MorseData j κ)

/-- The regular remainder of the total action outside the Morse window. -/
def R (ρ h : ℝ) : ℝ := piece C.b C.lo (D.g (-ρ)) h + piece C.b (D.g ρ) C.hi h

theorem R_analyticAt (hκ : κ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < D.ε) :
    AnalyticAt ℝ (D.R ρ) (C.v j) := (D.split hκ hρ hρε).1

theorem max_window (D : C.MorseData j (-1)) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < D.ε) (h : ℝ) :
    C.J h = D.R ρ h + √2 * MaxGerm.M ρ (deriv D.g) (h - C.v j) := by
  rw [(D.split (by norm_num) hρ hρε).2 h, MaxGerm.M, ← intervalIntegral.integral_const_mul, R]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show 2 * (h - C.v j - -1 * u ^ 2) = 2 * (u ^ 2 + (h - C.v j)) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem min_window (D : C.MorseData j 1) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < D.ε) (h : ℝ) :
    C.J h = D.R ρ h + ∫ u in -ρ..ρ, √(2 * (h - C.v j - u ^ 2)) * deriv D.g u := by
  rw [(D.split one_ne_zero hρ hρε).2 h, R]
  simp only [one_mul]

end MorseData

end Cell2

/-! ### Pairs of cells -/

open Cell2

/-- Two cells of the same combinatorial type: the same top, the same number of critical
points (hence the same types and the same order along the interval) and the same order of the
critical values by height. -/
structure Similar (C₁ C₂ : Cell2) : Prop where
  H_eq : C₁.H = C₂.H
  k_eq : C₁.k = C₂.k
  order : ∀ i j, 1 ≤ i → i ≤ C₁.k → 1 ≤ j → j ≤ C₁.k → (C₁.v i < C₁.v j ↔ C₂.v i < C₂.v j)

theorem Similar.symm {C₁ C₂ : Cell2} (hS : Similar C₁ C₂) : Similar C₂ C₁ :=
  ⟨hS.H_eq.symm, hS.k_eq.symm, fun i j h1 h2 h3 h4 =>
    (hS.order i j h1 (by have := hS.k_eq; omega) h3 (by have := hS.k_eq; omega)).symm⟩

/-- Critical values above `y` agree. -/
def Matched (C₁ C₂ : Cell2) (y : ℝ) : Prop :=
  ∀ i ≤ C₁.k + 1, (y < C₁.v i ∨ y < C₂.v i) → C₁.v i = C₂.v i

/-- Total actions and corresponding interior component lengths agree at `h`. -/
def Agree (C₁ C₂ : Cell2) (h : ℝ) : Prop :=
  C₁.J h = C₂.J h ∧ ∀ a d, C₁.IP a d h → C₁.comp a d h = C₂.comp a d h

/-- The descent invariant at `y`. -/
def Desc (C₁ C₂ : Cell2) (y : ℝ) : Prop := Matched C₁ C₂ y ∧ ∀ h ∈ Ioo y C₁.H, Agree C₁ C₂ h

variable {C₁ C₂ : Cell2}

theorem Similar.v_ends (hS : Similar C₁ C₂) {i : ℕ} (hi : i = 0 ∨ i = C₁.k + 1) :
    C₁.v i = C₂.v i := by
  rcases hi with rfl | rfl
  · rw [C₁.v_zero, C₂.v_zero, hS.H_eq]
  · rw [C₁.v_last, hS.k_eq, C₂.v_last, hS.H_eq]

theorem Matched.symm (hS : Similar C₁ C₂) {y : ℝ} (hM : Matched C₁ C₂ y) :
    Matched C₂ C₁ y := fun i hi h =>
  (hM i (by have := hS.k_eq; omega) h.symm).symm

theorem Matched.lt {y h : ℝ} (hM : Matched C₁ C₂ y) (hyh : y < h) {i : ℕ} (hi : i ≤ C₁.k + 1)
    (hlt : C₁.v i < h) : C₂.v i < h := by
  by_contra hc
  have hc' : h ≤ C₂.v i := not_lt.mp hc
  have := hM i hi (Or.inr (hyh.trans_le hc'))
  linarith

theorem Matched.gt {y h : ℝ} (hM : Matched C₁ C₂ y) (hyh : y < h) {i : ℕ} (hi : i ≤ C₁.k + 1)
    (hgt : h < C₁.v i) : h < C₂.v i := by
  have := hM i hi (Or.inl (hyh.trans hgt))
  linarith

theorem Cell2.IP.transfer (hS : Similar C₁ C₂) {y h : ℝ} (hM : Matched C₁ C₂ y) (hyh : y < h)
    {a d : ℕ} (hIP : C₁.IP a d h) : C₂.IP a d h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hIP
  have hk := hS.k_eq
  exact ⟨h1, h2, h3, by omega, hM.lt hyh (by omega) h5, hM.gt hyh (by omega) h6,
    hM.gt hyh (by omega) h7, hM.lt hyh (by omega) h8,
    fun r hr1 hr2 hr3 => hM.gt hyh (by omega) (h9 r hr1 hr2 hr3)⟩

theorem Cell2.SP.transfer (hS : Similar C₁ C₂) {j a d : ℕ} {y : ℝ} (hM : Matched C₁ C₂ y)
    (hA₂ : C₂.Away j y) (hyH : y < C₁.H) (hSP : C₁.SP j a d y) (ha : a ≠ j) (hd1 : d + 1 ≠ j) :
    C₂.SP j a d y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hSP
  have hk := hS.k_eq
  have hyH₂ : y < C₂.H := hS.H_eq ▸ hyH
  have hlt : ∀ i ≤ C₁.k + 1, i ≠ j → C₁.v i < y → C₂.v i < y := by
    intro i hi hij hlt
    rcases lt_or_gt_of_ne (hA₂.ne hyH₂ (by omega) hij) with h | h
    · exact h
    · have := hM i hi (Or.inr h); linarith
  have hgt : ∀ i ≤ C₁.k + 1, y < C₁.v i → y < C₂.v i := fun i hi h => by
    have := hM i hi (Or.inl h); linarith
  exact ⟨h1, h2, h3, by omega, hlt a (by omega) ha h5, hgt _ (by omega) h6, hgt d (by omega) h7,
    hlt _ (by omega) hd1 h8, fun r hr1 hr2 hr3 hrj => hgt r (by omega) (h9 r hr1 hr2 hr3 hrj)⟩

theorem Desc.symm (hS : Similar C₁ C₂) {y : ℝ} (hD : Desc C₁ C₂ y) : Desc C₂ C₁ y := by
  refine ⟨hD.1.symm hS, fun h hh => ?_⟩
  have hh' : h ∈ Ioo y C₁.H := by rw [hS.H_eq]; exact hh
  obtain ⟨hJ, hc⟩ := hD.2 h hh'
  exact ⟨hJ.symm, fun a d hIP => (hc a d (hIP.transfer hS.symm (hD.1.symm hS) hh.1)).symm⟩

theorem Cell2.ne_of_reg {C : Cell2} {y : ℝ} (hreg : ∀ i, 1 ≤ i → i ≤ C.k → C.v i ≠ y)
    (hyH : y < C.H) {i : ℕ} (hi : i ≤ C.k + 1) : C.v i ≠ y := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [C.v_zero]; exact hyH.ne'
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [C.v_last]; exact hyH.ne'
  exact hreg i hpos (by omega)

theorem tendsto_shift_right (y : ℝ) : Tendsto (fun t => y + t) (𝓝[>] 0) (𝓝[>] y) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun t => y + t) (𝓝 0) (𝓝 (y + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change y < y + t
    linarith

theorem exists_small {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ρ, 0 < ρ ∧ ρ < a ∧ ρ < b ∧ ρ < c := by
  refine ⟨min a (min b c) / 2, by positivity, ?_, ?_, ?_⟩
  · have := min_le_left a (min b c); have : 0 < min a (min b c) := by positivity
    linarith
  · have := min_le_right a (min b c); have := min_le_left b c
    have : 0 < min a (min b c) := by positivity
    linarith
  · have := min_le_right a (min b c); have := min_le_right b c
    have : 0 < min a (min b c) := by positivity
    linarith

/-! ### Continuation of the total actions -/

theorem J_eventually_eq {y : ℝ} (hyH : y < C₁.H) (hD : Desc C₁ C₂ y) {R₁ R₂ : ℝ → ℝ}
    (h₁ : AnalyticAt ℝ R₁ y) (h₂ : AnalyticAt ℝ R₂ y) (hJ : ∀ h, C₁.J h - C₂.J h = R₁ h - R₂ h) :
    ∀ᶠ h in 𝓝 y, C₁.J h = C₂.J h := by
  have hz := analytic_zero_of_right (h₁.sub h₂) (by
    filter_upwards [Ioo_mem_nhdsGT hyH] with h hh
    have := (hD.2 h hh).1
    change R₁ h - R₂ h = 0
    rw [← hJ, this, sub_self])
  filter_upwards [hz] with h hh
  have := hJ h
  change R₁ h - R₂ h = 0 at hh
  linarith

/-! ### Lone events are impossible -/

/-- **A lone maximum.** If the first arriving height is a maximum of the first cell and not a
critical value of the second, the logarithmic germ of the first action has nothing to match. -/
theorem no_lone_max (hS : Similar C₁ C₂) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ C₁.k) (he : Even j)
    (hD : Desc C₁ C₂ (C₁.v j)) (hreg : ∀ i, 1 ≤ i → i ≤ C₂.k → C₂.v i ≠ C₁.v j) : False := by
  set y := C₁.v j with hy
  have hyH : y < C₁.H := C₁.v_lt_H hj1 hjk
  obtain ⟨D⟩ := C₁.exists_morseData_max hj1 hjk he
  obtain ⟨p, r, hp⟩ := D.deriv_analyticAt
  obtain ⟨ρ₀, hρ₀, hexp⟩ := MaxGerm.maxPiece_expansion hp
  obtain ⟨ρ, hρ, hρ₀', hρε, -⟩ := exists_small hρ₀ D.ε_pos D.ε_pos
  obtain ⟨U, hU, hV, hUV⟩ := hexp ρ hρ hρ₀'
  have hJ2 : AnalyticAt ℝ C₂.J y :=
    C₂.J_analyticAt_regular (by rw [← hS.H_eq]; exact hyH.ne) hreg
  have hR := D.R_analyticAt (by norm_num) hρ hρε
  have hzero : ∀ᶠ t in 𝓝[>] 0, (D.R ρ (y + t) - C₂.J (y + t) + √2 * U t) +
      (√2 * MaxGerm.Vser p t) * log t = 0 := by
    filter_upwards [hUV.filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_gt ht),
      Ioo_mem_nhdsGT (sub_pos.mpr hyH)] with t h1 ht
    have hJ := (hD.2 (y + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    rw [D.max_window hρ hρε, show y + t - y = t by ring, h1, abs_of_pos ht.1] at hJ
    linarith
  obtain ⟨-, hV0⟩ := LogGerm.logGerm_eq_zero
    (((analyticAt_shift hR).sub (analyticAt_shift hJ2)).add (analyticAt_const.mul hU))
    (analyticAt_const.mul hV) hzero
  have hVs : ∀ᶠ t in 𝓝 0, MaxGerm.Vser p t = 0 := hV0.mono fun t ht => by
    have hs : (√2 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp ht).resolve_left hs
  have h0 := MaxGerm.coeff_even_eq_zero hp hVs 0
  rw [mul_zero, FormalMultilinearSeries.coeff, hp.hasFPowerSeriesAt.coeff_zero] at h0
  exact D.deriv_pos.ne' h0

/-- **A lone minimum.** If the first arriving height is a minimum of the first cell (not its
lowest) and not a critical value of the second, an incident interior component of the first
cell has a square-root term that the second cannot match. -/
theorem no_lone_min (hS : Similar C₁ C₂) {j : ℕ} (hjk : j ≤ C₁.k) (ho : Odd j)
    (hD : Desc C₁ C₂ (C₁.v j)) (hm : C₁.m < C₁.v j)
    (hreg : ∀ i, 1 ≤ i → i ≤ C₂.k → C₂.v i ≠ C₁.v j) : False := by
  have hj1 : 1 ≤ j := ho.pos
  have hjo : j % 2 = 1 := Nat.odd_iff.mp ho
  have hk := hS.k_eq
  set y := C₁.v j with hy
  have hyH : y < C₁.H := C₁.v_lt_H hj1 hjk
  have hyH₂ : y < C₂.H := hS.H_eq ▸ hyH
  obtain ⟨D⟩ := C₁.exists_morseData_min hjk ho
  obtain ⟨j₀, hj₀k, hj₀o, hj₀v⟩ := C₁.exists_min_eq_m
  obtain ⟨a, d, hinc, hev⟩ := C₁.exists_incident hjk hjo
    ⟨j₀, hj₀k, Nat.odd_iff.mp hj₀o, fun e => by rw [e] at hj₀v; linarith,
      by rw [hj₀v]; exact hm⟩
  have hA₁ := C₁.away_of_eq hj1 hjk
  have hne₂ : ∀ i ≤ C₂.k + 1, C₂.v i ≠ y := fun i hi => C₂.ne_of_reg hreg hyH₂ hi
  have hall : ∀ᶠ h in 𝓝[>] y, C₁.IP a d h ∧ C₁.Near y h ∧ C₂.Near y h ∧ h ∈ Ioo y C₁.H :=
    hev.and (((C₁.eventually_near y).filter_mono nhdsWithin_le_nhds).and
      (((C₂.eventually_near y).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hyH)))
  obtain ⟨h₀, hIP, hN₁, hN₂, hh₀⟩ := hall.exists
  have hIP₂ := hIP.transfer hS hD.1 hh₀.1
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := hIP
  obtain ⟨-, -, -, -, h5', h6', h7', h8', -⟩ := hIP₂
  have hcomp : ∀ᶠ t in 𝓝[>] 0, C₁.comp a d (y + t) = C₂.comp a d (y + t) :=
    (tendsto_shift_right y).eventually (by
      filter_upwards [hall] with h hh using (hD.2 h hh.2.2.2).2 a d hh.1)
  have hσ₂a : AnalyticAt ℝ (C₂.σ a) y := C₂.σ_analyticAt_inc (by omega)
    ((hN₂.lt_iff (by omega) (hne₂ a (by omega))).mp h5')
    ((hN₂.gt_iff (by omega) (hne₂ _ (by omega))).mp h6')
  have hσ₂d : AnalyticAt ℝ (C₂.σ d) y := C₂.σ_analyticAt_dec (by omega)
    ((hN₂.lt_iff (by omega) (hne₂ _ (by omega))).mp h8')
    ((hN₂.gt_iff (by omega) (hne₂ d (by omega))).mp h7')
  rcases hinc with hd | ha
  · have hσ₁a : AnalyticAt ℝ (C₁.σ a) y := C₁.σ_analyticAt_inc (by omega)
      ((hN₁.lt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h5)
      ((hN₁.gt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h6)
    refine ParityGerm.not_sqrt_germ D.analytic0 D.deriv_pos ((analyticAt_shift hσ₁a).add
      ((analyticAt_shift hσ₂d).sub (analyticAt_shift hσ₂a))) ?_
    filter_upwards [hcomp, Ioo_mem_nhdsGT (pow_pos D.ε_pos 2)] with t hc ht
    have hl := D.σ_left ht
    rw [show j - 1 = d by omega, one_mul] at hl
    change D.g (-√t) = C₁.σ a (y + t) + (C₂.σ d (y + t) - C₂.σ a (y + t))
    rw [← hl]
    unfold Cell2.comp at hc
    linarith
  · have hσ₁d : AnalyticAt ℝ (C₁.σ d) y := C₁.σ_analyticAt_dec (by omega)
      ((hN₁.lt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h8)
      ((hN₁.gt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h7)
    refine ParityGerm.not_sqrt_germ_pos D.analytic0 D.deriv_pos ((analyticAt_shift hσ₁d).sub
      ((analyticAt_shift hσ₂d).sub (analyticAt_shift hσ₂a))) ?_
    filter_upwards [hcomp, Ioo_mem_nhdsGT (pow_pos D.ε_pos 2)] with t hc ht
    have hr := D.σ_right ht
    rw [one_mul] at hr
    rw [ha] at hc
    change D.g (√t) = C₁.σ d (y + t) - (C₂.σ d (y + t) - C₂.σ a (y + t))
    rw [ha, ← hr]
    unfold Cell2.comp at hc
    linarith

theorem no_lone (hS : Similar C₁ C₂) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ C₁.k)
    (hD : Desc C₁ C₂ (C₁.v j)) (hm : C₁.m < C₁.v j)
    (hreg : ∀ i, 1 ≤ i → i ≤ C₂.k → C₂.v i ≠ C₁.v j) : False := by
  rcases Nat.even_or_odd j with he | ho
  · exact no_lone_max hS hj1 hjk he hD hreg
  · exact no_lone_min hS hjk ho hD hm hreg

/-- **The first arriving height is shared.** -/
theorem matchedAt (hS : Similar C₁ C₂) {y : ℝ} (hD : Desc C₁ C₂ y) (hm : max C₁.m C₂.m < y)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ C₁.k) (hv : C₁.v i = y) : C₂.v i = y := by
  have hk := hS.k_eq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hreg : ∀ i', 1 ≤ i' → i' ≤ C₂.k → C₂.v i' ≠ C₁.v i := by
      intro i' h1 h2 he
      rw [hv] at he
      have hii : i' ≠ i := fun e => by rw [e] at he; exact hne he
      have h1v : C₁.v i' ≠ y := fun e =>
        hii (C₁.v_inj h1 (by omega) hi1 hik (e.trans hv.symm))
      rcases lt_or_gt_of_ne h1v with h3 | h3
      · have := (hS.order i' i h1 (by omega) hi1 hik).mp (by rw [hv]; exact h3)
        linarith
      · have := hD.1 i' (by omega) (Or.inl h3); linarith
    subst hv
    exact no_lone hS hi1 hik hD (lt_of_le_of_lt (le_max_left _ _) hm) hreg
  · have := hD.1 i (by omega) (Or.inr hgt); linarith

/-! ### Shared events -/

/-- The gap between the two branches at a shared critical point, from equal odd parts. -/
theorem gap_eq {j : ℕ} {κ : ℝ} (D₁ : C₁.MorseData j κ) (D₂ : C₂.MorseData j κ)
    (hv : C₁.v j = C₂.v j) (hOP : ∀ᶠ u in 𝓝 0, D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u)) :
    ∀ᶠ t in 𝓝[>] 0, C₁.σ j (C₁.v j + κ * t) - C₁.σ (j - 1) (C₁.v j + κ * t) =
      C₂.σ j (C₁.v j + κ * t) - C₂.σ (j - 1) (C₁.v j + κ * t) := by
  filter_upwards [Ioo_mem_nhdsGT (pow_pos D₁.ε_pos 2), Ioo_mem_nhdsGT (pow_pos D₂.ε_pos 2),
    tendsto_sqrt_right.eventually hOP] with t h1 h2 h3
  rw [D₁.σ_right h1, D₁.σ_left h1, hv, D₂.σ_right h2, D₂.σ_left h2]
  exact h3

/-- **A shared maximum.** The logarithmic germs give equal even parts of `g'`, hence equal
windows, equal total actions just below, and equal odd parts of `g`. -/
theorem max_event {j : ℕ} (hD : Desc C₁ C₂ (C₁.v j)) (hv : C₂.v j = C₁.v j)
    (D₁ : C₁.MorseData j (-1)) (D₂ : C₂.MorseData j (-1)) :
    (∀ᶠ h in 𝓝 (C₁.v j), C₁.J h = C₂.J h) ∧
      ∀ᶠ u in 𝓝 0, D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u) := by
  have hyH : C₁.v j < C₁.H := C₁.v_lt_H D₁.j_pos D₁.j_le
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have heven : ∀ᶠ x in 𝓝 0,
      deriv D₁.g x + deriv D₁.g (-x) = deriv D₂.g x + deriv D₂.g (-x) := by
    refine MaxGerm.even_eq_of_window D₁.deriv_analyticAt D₂.deriv_analyticAt fun ρ₀ hρ₀ => ?_
    obtain ⟨ρ, hρ, hρ₀', hρ1, hρ2⟩ := exists_small hρ₀ D₁.ε_pos D₂.ε_pos
    have hR₁ := analyticAt_shift (D₁.R_analyticAt (by norm_num) hρ hρ1)
    have hR₂ := analyticAt_shift (D₂.R_analyticAt (by norm_num) hρ hρ2)
    rw [hv] at hR₂
    refine ⟨ρ, hρ, hρ₀', fun t => (D₁.R ρ (C₁.v j + t) - D₂.R ρ (C₁.v j + t)) / √2,
      (hR₁.sub hR₂).div_const, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hyH)] with t ht
    have hJ := (hD.2 (C₁.v j + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    rw [D₁.max_window hρ hρ1, D₂.max_window hρ hρ2, hv,
      show C₁.v j + t - C₁.v j = t by ring] at hJ
    have : √2 * ((D₁.R ρ (C₁.v j + t) - D₂.R ρ (C₁.v j + t)) / √2 +
        (MaxGerm.M ρ (deriv D₁.g) t - MaxGerm.M ρ (deriv D₂.g) t)) = 0 := by
      rw [mul_add, mul_div_cancel₀ _ hs]; linarith
    exact (mul_eq_zero.mp this).resolve_left hs
  refine ⟨?_, ParityGerm.odd_part_of_deriv D₁.analytic0 D₂.analytic0 heven⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp heven
  obtain ⟨ρ, hρ, hρη, hρ1, hρ2⟩ := exists_small hη D₁.ε_pos D₂.ε_pos
  have hR₂ : AnalyticAt ℝ (D₂.R ρ) (C₁.v j) := by
    rw [← hv]; exact D₂.R_analyticAt (by norm_num) hρ hρ2
  refine J_eventually_eq hyH hD (D₁.R_analyticAt (by norm_num) hρ hρ1) hR₂ fun h => ?_
  rw [D₁.max_window hρ hρ1, D₂.max_window hρ hρ2, hv,
    MaxGerm.M_eq_of_even hρ.le (D₁.continuousOn_deriv hρ1) (D₂.continuousOn_deriv hρ2)
      (fun x hx => hball x (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hx.1, hx.2]))]
  ring

/-- **A shared minimum: odd parts.** An incident interior component has equal lengths just
above; its far end is regular, so the odd parts of the two Morse coordinates agree. -/
theorem min_oddPart (hS : Similar C₁ C₂) {j : ℕ} (hjk : j ≤ C₁.k) (ho : Odd j)
    (hD : Desc C₁ C₂ (C₁.v j)) (hm : C₁.m < C₁.v j) (hv : C₂.v j = C₁.v j)
    (D₁ : C₁.MorseData j 1) (D₂ : C₂.MorseData j 1) :
    ∀ᶠ u in 𝓝 0, D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u) := by
  have hj1 : 1 ≤ j := ho.pos
  have hjo : j % 2 = 1 := Nat.odd_iff.mp ho
  have hk := hS.k_eq
  set y := C₁.v j with hy
  have hyH : y < C₁.H := C₁.v_lt_H hj1 hjk
  have hyH₂ : y < C₂.H := hS.H_eq ▸ hyH
  obtain ⟨j₀, hj₀k, hj₀o, hj₀v⟩ := C₁.exists_min_eq_m
  obtain ⟨a, d, hinc, hev⟩ := C₁.exists_incident hjk hjo
    ⟨j₀, hj₀k, Nat.odd_iff.mp hj₀o, fun e => by rw [e] at hj₀v; linarith,
      by rw [hj₀v]; exact hm⟩
  have hA₁ := C₁.away_of_eq hj1 hjk
  have hA₂ : C₂.Away j y := by
    have := C₂.away_of_eq hj1 (by omega); rwa [hv] at this
  have hall : ∀ᶠ h in 𝓝[>] y, C₁.IP a d h ∧ C₁.Near y h ∧ C₂.Near y h ∧ h ∈ Ioo y C₁.H :=
    hev.and (((C₁.eventually_near y).filter_mono nhdsWithin_le_nhds).and
      (((C₂.eventually_near y).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hyH)))
  obtain ⟨h₀, hIP, hN₁, hN₂, hh₀⟩ := hall.exists
  have hIP₂ := hIP.transfer hS hD.1 hh₀.1
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := hIP
  obtain ⟨-, -, -, -, h5', h6', h7', h8', -⟩ := hIP₂
  have hcomp : ∀ᶠ t in 𝓝[>] 0, C₁.comp a d (y + t) = C₂.comp a d (y + t) :=
    (tendsto_shift_right y).eventually (by
      filter_upwards [hall] with h hh using (hD.2 h hh.2.2.2).2 a d hh.1)
  have hG := D₁.analytic0.sub D₂.analytic0
  have hfin : ∀ᶠ u in 𝓝 0, (D₁.g - D₂.g) (-u) = (D₁.g - D₂.g) u →
      D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u) := Eventually.of_forall fun u hu => by
    simp only [Pi.sub_apply] at hu; linarith
  rcases hinc with hd | ha
  · have hσ₁a : AnalyticAt ℝ (C₁.σ a) y := C₁.σ_analyticAt_inc (by omega)
      ((hN₁.lt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h5)
      ((hN₁.gt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h6)
    have hσ₂a : AnalyticAt ℝ (C₂.σ a) y := C₂.σ_analyticAt_inc (by omega)
      ((hN₂.lt_iff (by omega) (hA₂.ne hyH₂ (by omega) (by omega))).mp h5')
      ((hN₂.gt_iff (by omega) (hA₂.ne hyH₂ (by omega) (by omega))).mp h6')
    have := ParityGerm.even_of_sqrt_germ hG ((analyticAt_shift hσ₁a).sub
      (analyticAt_shift hσ₂a)) (by
        filter_upwards [hcomp, Ioo_mem_nhdsGT (pow_pos D₁.ε_pos 2),
          Ioo_mem_nhdsGT (pow_pos D₂.ε_pos 2)] with t hc ht1 ht2
        have hl1 := D₁.σ_left ht1
        have hl2 := D₂.σ_left ht2
        rw [show j - 1 = d by omega, one_mul] at hl1 hl2
        rw [hv] at hl2
        change D₁.g (-√t) - D₂.g (-√t) = C₁.σ a (y + t) - C₂.σ a (y + t)
        rw [← hl1, ← hl2]
        unfold Cell2.comp at hc
        linarith)
    filter_upwards [this, hfin] with u h1 h2 using h2 h1
  · have hσ₁d : AnalyticAt ℝ (C₁.σ d) y := C₁.σ_analyticAt_dec (by omega)
      ((hN₁.lt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h8)
      ((hN₁.gt_iff (by omega) (hA₁.ne hyH (by omega) (by omega))).mp h7)
    have hσ₂d : AnalyticAt ℝ (C₂.σ d) y := C₂.σ_analyticAt_dec (by omega)
      ((hN₂.lt_iff (by omega) (hA₂.ne hyH₂ (by omega) (by omega))).mp h8')
      ((hN₂.gt_iff (by omega) (hA₂.ne hyH₂ (by omega) (by omega))).mp h7')
    have := ParityGerm.even_of_sqrt_germ_pos hG ((analyticAt_shift hσ₁d).sub
      (analyticAt_shift hσ₂d)) (by
        filter_upwards [hcomp, Ioo_mem_nhdsGT (pow_pos D₁.ε_pos 2),
          Ioo_mem_nhdsGT (pow_pos D₂.ε_pos 2)] with t hc ht1 ht2
        have hr1 := D₁.σ_right ht1
        have hr2 := D₂.σ_right ht2
        rw [one_mul] at hr1 hr2
        rw [hv] at hr2
        rw [ha] at hc
        change D₁.g (√t) - D₂.g (√t) = C₁.σ d (y + t) - C₂.σ d (y + t)
        rw [← hr1, ← hr2]
        unfold Cell2.comp at hc
        linarith)
    filter_upwards [this, hfin] with u h1 h2 using h2 h1

/-- **A shared minimum: actions.** Equal odd parts of `g` give equal windows, hence equal total
actions just below. -/
theorem min_event {j : ℕ} (hD : Desc C₁ C₂ (C₁.v j)) (hv : C₂.v j = C₁.v j)
    (D₁ : C₁.MorseData j 1) (D₂ : C₂.MorseData j 1)
    (hOP : ∀ᶠ u in 𝓝 0, D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u)) :
    ∀ᶠ h in 𝓝 (C₁.v j), C₁.J h = C₂.J h := by
  have hyH : C₁.v j < C₁.H := C₁.v_lt_H D₁.j_pos D₁.j_le
  have heven := ParityGerm.odd_part_deriv D₁.analytic0 D₂.analytic0 hOP
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp heven
  obtain ⟨ρ, hρ, hρη, hρ1, hρ2⟩ := exists_small hη D₁.ε_pos D₂.ε_pos
  have hR₂ : AnalyticAt ℝ (D₂.R ρ) (C₁.v j) := by
    rw [← hv]; exact D₂.R_analyticAt one_ne_zero hρ hρ2
  refine J_eventually_eq hyH hD (D₁.R_analyticAt one_ne_zero hρ hρ1) hR₂ fun h => ?_
  rw [D₁.min_window hρ hρ1, D₂.min_window hρ hρ2, hv]
  have hf : Continuous fun u : ℝ => √(2 * (h - C₁.v j - u ^ 2)) := by fun_prop
  have hint := MaxGerm.integral_even_eq hρ.le (fun x => by simp only [neg_sq])
    (fun x hx => hball x (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2]))
    ((hf.continuousOn.mul (D₁.continuousOn_deriv hρ1)).intervalIntegrable_of_Icc
      (by linarith))
    ((hf.continuousOn.mul (D₂.continuousOn_deriv hρ2)).intervalIntegrable_of_Icc
      (by linarith))
  rw [hint]
  ring

/-! ### Interior component lengths -/

theorem comps_right {y : ℝ} (hyH : y < C₁.H) (hD : Desc C₁ C₂ y) (a d : ℕ) :
    ∀ᶠ h in 𝓝[>] y, C₁.IP a d h → C₁.comp a d h = C₂.comp a d h := by
  filter_upwards [Ioo_mem_nhdsGT hyH] with h hh using (hD.2 h hh).2 a d

/-- Components not touching the event continue analytically. -/
theorem comps_avoid (hS : Similar C₁ C₂) {y : ℝ} (hyH : y < C₁.H) (hD : Desc C₁ C₂ y) {j : ℕ}
    (hA₁ : C₁.Away j y) (hA₂ : C₂.Away j y) {a d : ℕ} (ha : a ≠ j) (ha1 : a + 1 ≠ j)
    (hd : d ≠ j) (hd1 : d + 1 ≠ j) (hmid : a < j → j < d → j % 2 = 1 → False) :
    ∀ᶠ h in 𝓝 y, C₁.IP a d h → C₁.comp a d h = C₂.comp a d h := by
  by_cases hex : ∃ h₀, C₁.Near y h₀ ∧ C₁.IP a d h₀
  · obtain ⟨h₀, hN₀, hIP₀⟩ := hex
    have hSP₁ := hIP₀.toSP hN₀ hA₁ hyH ha ha1 hd hd1
    have hSP₂ := hSP₁.transfer hS hD.1 hA₂ hyH ha hd1
    have hr : ∀ᶠ h in 𝓝[>] y, C₁.comp a d h - C₂.comp a d h = 0 := by
      filter_upwards [(C₁.eventually_near y).filter_mono nhdsWithin_le_nhds,
        comps_right hyH hD a d] with h hN hc
      rw [hc (hSP₁.toIP hN fun h1 h2 h3 => (hmid h1 h2 h3).elim), sub_self]
    filter_upwards [analytic_zero_of_right (hSP₁.comp_analyticAt.sub hSP₂.comp_analyticAt) hr]
      with h hh _
    change C₁.comp a d h - C₂.comp a d h = 0 at hh
    linarith
  · filter_upwards [C₁.eventually_near y] with h hN hIP
    exact (hex ⟨h, hN, hIP⟩).elim

/-- **Components at a shared maximum.** The newborn component has equal lengths by the equal
odd parts; the other components touching the maximum are not interior near it. -/
theorem comps_max {j : ℕ} (hje : j % 2 = 0) (hD : Desc C₁ C₂ (C₁.v j)) (hv : C₂.v j = C₁.v j)
    (D₁ : C₁.MorseData j (-1)) (D₂ : C₂.MorseData j (-1))
    (hOP : ∀ᶠ u in 𝓝 0, D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u)) {a d : ℕ}
    (hinv : a + 1 = j ∨ d = j) :
    ∀ᶠ h in 𝓝 (C₁.v j), C₁.IP a d h → C₁.comp a d h = C₂.comp a d h := by
  have hj1 := D₁.j_pos
  have hjk := D₁.j_le
  have hyH : C₁.v j < C₁.H := C₁.v_lt_H hj1 hjk
  refine eventually_of_sides ?_ ?_ (comps_right hyH hD a d)
  · by_cases hnew : a + 1 = j ∧ d = j
    · obtain ⟨ha, hd⟩ := hnew
      have hg := gap_eq D₁ D₂ hv.symm hOP
      filter_upwards [(tendsto_sub_left (C₁.v j)).eventually hg] with h hh _
      rw [show C₁.v j + -1 * (C₁.v j - h) = h by ring] at hh
      unfold Cell2.comp
      rw [hd, show a = j - 1 by omega]
      exact hh
    · filter_upwards [(C₁.eventually_near (C₁.v j)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with h hN (hh : h < C₁.v j) hIP
      exfalso
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hIP
      rcases hinv with ha | hd
      · have hd' : d ≠ j := fun e => hnew ⟨ha, e⟩
        have hlt := C₁.v_succ_lt hjk (Nat.even_iff.mpr hje)
        have e1 := h9 (j + 1) (by omega) (by omega) (by omega)
        have e2 := (hN (j + 1) (by omega)).1 hlt
        linarith
      · have ha' : a + 1 ≠ j := fun e => hnew ⟨e, hd⟩
        have hlt := C₁.v_lt_succ (i := j - 1) (by omega) (Nat.odd_iff.mpr (by omega))
        rw [show j - 1 + 1 = j by omega] at hlt
        have e1 := h9 (j - 1) (by omega) (by omega) (by omega)
        have e2 := (hN (j - 1) (by omega)).1 hlt
        linarith
  · intro hIP
    exfalso
    obtain ⟨-, -, -, -, -, h6, h7, -, -⟩ := hIP
    rcases hinv with ha | hd
    · rw [ha] at h6; exact lt_irrefl _ h6
    · rw [hd] at h7; exact lt_irrefl _ h7

/-- **Components at a shared minimum.** A merged component is the sum of the two incident
components and the gap, all equal just above; its ends are regular, so its length continues
below. The incident components are not interior below. -/
theorem comps_min (hS : Similar C₁ C₂) {j : ℕ} (hjo : j % 2 = 1) (hD : Desc C₁ C₂ (C₁.v j))
    (hv : C₂.v j = C₁.v j) (D₁ : C₁.MorseData j 1) (D₂ : C₂.MorseData j 1)
    (hOP : ∀ᶠ u in 𝓝 0, D₁.g u - D₁.g (-u) = D₂.g u - D₂.g (-u)) {a d : ℕ}
    (hinv : a = j ∨ d + 1 = j ∨ (a < j ∧ j < d)) :
    ∀ᶠ h in 𝓝 (C₁.v j), C₁.IP a d h → C₁.comp a d h = C₂.comp a d h := by
  have hj1 := D₁.j_pos
  have hjk := D₁.j_le
  have hk := hS.k_eq
  have hyH : C₁.v j < C₁.H := C₁.v_lt_H hj1 hjk
  have hA₁ := C₁.away_of_eq hj1 hjk
  have hA₂ : C₂.Away j (C₁.v j) := by
    have := C₂.away_of_eq hj1 (by omega); rwa [hv] at this
  refine eventually_of_sides ?_ ?_ (comps_right hyH hD a d)
  · by_cases hmerge : a < j ∧ j < d
    · by_cases hex : ∃ h₀, h₀ < C₁.v j ∧ C₁.Near (C₁.v j) h₀ ∧ C₁.IP a d h₀
      · obtain ⟨h₀, -, hN₀, hIP₀⟩ := hex
        have hpar := hIP₀.1
        have hSP₁ := hIP₀.toSP hN₀ hA₁ hyH (by omega) (by omega) (by omega) (by omega)
        have hSP₂ := hSP₁.transfer hS hD.1 hA₂ hyH (by omega) (by omega)
        have hg := gap_eq D₁ D₂ hv.symm hOP
        have hr : ∀ᶠ h in 𝓝[>] (C₁.v j), C₁.comp a d h - C₂.comp a d h = 0 := by
          filter_upwards [(tendsto_sub_right (C₁.v j)).eventually hg,
            (C₁.eventually_near (C₁.v j)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
            Ioo_mem_nhdsGT hyH] with h hgap hN (hyh : C₁.v j < h) hhH
          rw [show C₁.v j + 1 * (h - C₁.v j) = h by ring] at hgap
          have hl := (hD.2 h hhH).2 a (j - 1) (hSP₁.split_left hmerge.1 hmerge.2 hjo hN hyh)
          have hr := (hD.2 h hhH).2 j d (hSP₁.split_right hmerge.1 hmerge.2 hjo hN hyh)
          unfold Cell2.comp at hl hr ⊢
          linarith
        filter_upwards [(analytic_zero_of_right
          (hSP₁.comp_analyticAt.sub hSP₂.comp_analyticAt) hr).filter_mono nhdsWithin_le_nhds]
          with h hh _
        change C₁.comp a d h - C₂.comp a d h = 0 at hh
        linarith
      · filter_upwards [(C₁.eventually_near (C₁.v j)).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with h hN (hh : h < C₁.v j) hIP
        exact (hex ⟨h, hh, hN, hIP⟩).elim
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h < C₁.v j) hIP
      exfalso
      obtain ⟨-, -, -, -, h5, -, -, h8, -⟩ := hIP
      rcases hinv with ha | hd | hm
      · rw [ha] at h5; linarith
      · rw [hd] at h8; linarith
      · exact hmerge hm
  · intro hIP
    exfalso
    obtain ⟨-, -, -, -, h5, -, -, h8, h9⟩ := hIP
    rcases hinv with ha | hd | hm
    · rw [ha] at h5; exact lt_irrefl _ h5
    · rw [hd] at h8; exact lt_irrefl _ h8
    · exact lt_irrefl _ (h9 j hm.1 hm.2 hjo)

/-! ### The descent -/

theorem eventually_agree {y : ℝ} (hJ : ∀ᶠ h in 𝓝 y, C₁.J h = C₂.J h)
    (hc : ∀ a d, ∀ᶠ h in 𝓝 y, C₁.IP a d h → C₁.comp a d h = C₂.comp a d h) :
    ∀ᶠ h in 𝓝 y, Agree C₁ C₂ h := by
  have : ∀ᶠ h in 𝓝 y, ∀ a ∈ Finset.range C₁.k, ∀ d ∈ Finset.range C₁.k,
      C₁.IP a d h → C₁.comp a d h = C₂.comp a d h := by
    rw [eventually_all_finset]
    intro a _
    rw [eventually_all_finset]
    intro d _
    exact hc a d
  filter_upwards [hJ, this] with h h1 h2
  exact ⟨h1, fun a d hIP => h2 a (Finset.mem_range.mpr hIP.bounds.1) d
    (Finset.mem_range.mpr hIP.bounds.2) hIP⟩

/-- **One step of the descent:** agreement continues through the height `y`. -/
theorem step (hS : Similar C₁ C₂) {y : ℝ} (hD : Desc C₁ C₂ y) (hm : max C₁.m C₂.m < y)
    (hyH : y < C₁.H) : ∀ᶠ h in 𝓝 y, Agree C₁ C₂ h := by
  have hk := hS.k_eq
  have hyH₂ : y < C₂.H := hS.H_eq ▸ hyH
  have hm₁ : C₁.m < y := lt_of_le_of_lt (le_max_left _ _) hm
  have hM2 : ∀ i, 1 ≤ i → i ≤ C₁.k → C₂.v i = y → C₁.v i = y := fun i h1 h2 hv =>
    matchedAt hS.symm (hD.symm hS) (by rwa [max_comm]) h1 (by omega) hv
  have hvac : ∀ a d, ¬(a % 2 = 1 ∧ d % 2 = 0 ∧ a < d) →
      ∀ᶠ h in 𝓝 y, C₁.IP a d h → C₁.comp a d h = C₂.comp a d h := fun a d hn =>
    Eventually.of_forall fun h hIP => (hn ⟨hIP.1, hIP.2.1, hIP.2.2.1⟩).elim
  by_cases hev : ∃ j, 1 ≤ j ∧ j ≤ C₁.k ∧ C₁.v j = y
  · obtain ⟨j, hj1, hjk, hvj⟩ := hev
    have hv2 : C₂.v j = y := matchedAt hS hD hm hj1 hjk hvj
    subst hvj
    have hA₁ := C₁.away_of_eq hj1 hjk
    have hA₂ : C₂.Away j (C₁.v j) := by
      have := C₂.away_of_eq hj1 (by omega); rwa [hv2] at this
    rcases Nat.even_or_odd j with he | ho
    · have hje := Nat.even_iff.mp he
      obtain ⟨D₁⟩ := C₁.exists_morseData_max hj1 hjk he
      obtain ⟨D₂⟩ := C₂.exists_morseData_max hj1 (by omega) he
      obtain ⟨hJ, hOP⟩ := max_event hD hv2 D₁ D₂
      refine eventually_agree hJ fun a d => ?_
      by_cases hpar : a % 2 = 1 ∧ d % 2 = 0 ∧ a < d
      · by_cases hinv : a + 1 = j ∨ d = j
        · exact comps_max hje hD hv2 D₁ D₂ hOP hinv
        · exact comps_avoid hS hyH hD hA₁ hA₂ (by omega) (by omega) (by omega) (by omega)
            fun _ _ h => by omega
      · exact hvac a d hpar
    · have hjo := Nat.odd_iff.mp ho
      obtain ⟨D₁⟩ := C₁.exists_morseData_min hjk ho
      obtain ⟨D₂⟩ := C₂.exists_morseData_min (by omega) ho
      have hOP := min_oddPart hS hjk ho hD hm₁ hv2 D₁ D₂
      refine eventually_agree (min_event hD hv2 D₁ D₂ hOP) fun a d => ?_
      by_cases hpar : a % 2 = 1 ∧ d % 2 = 0 ∧ a < d
      · by_cases hinv : a = j ∨ d + 1 = j ∨ (a < j ∧ j < d)
        · exact comps_min hS hjo hD hv2 D₁ D₂ hOP hinv
        · exact comps_avoid hS hyH hD hA₁ hA₂ (by omega) (by omega) (by omega) (by omega)
            fun h1 h2 _ => hinv (Or.inr (Or.inr ⟨h1, h2⟩))
      · exact hvac a d hpar
  · have hreg₁ : ∀ i, 1 ≤ i → i ≤ C₁.k → C₁.v i ≠ y := fun i h1 h2 e => hev ⟨i, h1, h2, e⟩
    have hreg₂ : ∀ i, 1 ≤ i → i ≤ C₂.k → C₂.v i ≠ y := fun i h1 h2 e =>
      hev ⟨i, h1, by omega, hM2 i h1 (by omega) e⟩
    have hJ := J_eventually_eq hyH hD (C₁.J_analyticAt_regular hyH.ne hreg₁)
      (C₂.J_analyticAt_regular hyH₂.ne hreg₂) fun h => rfl
    refine eventually_agree hJ fun a d => ?_
    by_cases hpar : a % 2 = 1 ∧ d % 2 = 0 ∧ a < d
    · exact comps_avoid (j := 0) hS hyH hD (fun i h1 h2 _ => hreg₁ i h1 h2)
        (fun i h1 h2 _ => hreg₂ i h1 h2) (by omega) (by omega) (by omega) (by omega)
        fun h _ _ => by omega
    · exact hvac a d hpar

/-- **The descent.** Equality of the total actions just below `H` propagates down to
`max m₁ m₂`. -/
theorem descent (hS : Similar C₁ C₂)
    (htop : ∃ ε > 0, ∀ h ∈ Ioo (C₁.H - ε) C₁.H, C₁.J h = C₂.J h) :
    ∀ h ∈ Ioo (max C₁.m C₂.m) C₁.H, C₁.J h = C₂.J h := by
  obtain ⟨ε, hε, hJtop⟩ := htop
  have hk := hS.k_eq
  set mm := max C₁.m C₂.m with hmm
  have hmmH : mm < C₁.H := max_lt C₁.m_lt_H (hS.H_eq ▸ C₂.m_lt_H)
  -- the critical values lie below a level under `H`
  have hcv : ∀ᶠ h in 𝓝 C₁.H, ∀ i ∈ Finset.Icc 1 C₁.k, C₁.v i < h ∧ C₂.v i < h := by
    rw [eventually_all_finset]
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact (lt_mem_nhds (C₁.v_lt_H hi.1 hi.2)).and
      (lt_mem_nhds (by rw [hS.H_eq]; exact C₂.v_lt_H hi.1 (by omega)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hcv
  set y₀ := max (max mm (C₁.H - ε / 2)) (C₁.H - δ / 2) with hy₀
  have hy₀1 : mm ≤ y₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hy₀2 : C₁.H - ε / 2 ≤ y₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hy₀3 : C₁.H - δ / 2 ≤ y₀ := le_max_right _ _
  have hy₀H : y₀ < C₁.H := max_lt (max_lt hmmH (by linarith)) (by linarith)
  have hy₀c : ∀ i, 1 ≤ i → i ≤ C₁.k → C₁.v i < y₀ ∧ C₂.v i < y₀ := fun i h1 h2 =>
    hball y₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
      i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hD₀ : Desc C₁ C₂ y₀ := by
    refine ⟨fun i hi hgt => ?_, fun h hh => ⟨hJtop h ⟨by linarith [hh.1], hh.2⟩,
      fun a d hIP => ?_⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact hS.v_ends (Or.inl rfl)
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hS.v_ends (Or.inr rfl)
      have := hy₀c i hpos (by omega)
      rcases hgt with h | h <;> linarith [this.1, this.2]
    · exfalso
      have hb := hIP.bounds
      have := (hy₀c (a + 1) (by omega) (by omega)).1
      linarith [hIP.2.2.2.2.2.1, hh.1]
  set S := {y | mm ≤ y ∧ Desc C₁ C₂ y} with hSdef
  have hy₀S : y₀ ∈ S := ⟨hy₀1, hD₀⟩
  have hSne : S.Nonempty := ⟨_, hy₀S⟩
  have hbdd : BddBelow S := ⟨mm, fun y hy => hy.1⟩
  set a := sInf S with ha
  have hmma : mm ≤ a := le_csInf hSne fun y hy => hy.1
  have haH : a < C₁.H := (csInf_le hbdd hy₀S).trans_lt hy₀H
  have hDa : Desc C₁ C₂ a := by
    refine ⟨fun i hi hgt => ?_, fun h hh => ?_⟩
    · have hlt : a < max (C₁.v i) (C₂.v i) := by
        rcases hgt with h | h
        · exact lt_max_of_lt_left h
        · exact lt_max_of_lt_right h
      obtain ⟨y, hyS, hy⟩ := exists_lt_of_csInf_lt hSne hlt
      exact hyS.2.1 i hi (lt_max_iff.mp hy)
    · obtain ⟨y, hyS, hy⟩ := exists_lt_of_csInf_lt hSne hh.1
      exact hyS.2.2 h ⟨hy, hh.2⟩
  rcases eq_or_lt_of_le hmma with he | hlt
  · intro h hh
    exact (hDa.2 h ⟨he ▸ hh.1, hh.2⟩).1
  exfalso
  have hnear := (step hS hDa hlt haH).and ((C₁.eventually_near a).and (C₂.eventually_near a))
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  set y' := max mm (a - η / 2) with hy'
  have hy'1 : a - η / 2 ≤ y' := le_max_right _ _
  have hy'a : y' < a := max_lt hlt (by linarith)
  have hmem : ∀ h, y' ≤ h → h ≤ a → h ∈ Metric.ball a η := fun h h1 h2 => by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  have hy'S : y' ∈ S := by
    refine ⟨le_max_left _ _, fun i hi hgt => ?_, fun h hh => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact hS.v_ends (Or.inl rfl)
      rcases eq_or_lt_of_le hi with rfl | hlt'
      · exact hS.v_ends (Or.inr rfl)
      have hik : i ≤ C₁.k := by omega
      by_cases hup : a < C₁.v i ∨ a < C₂.v i
      · exact hDa.1 i hi hup
      have hup' := not_or.mp hup
      have h1' := not_lt.mp hup'.1
      have h2' := not_lt.mp hup'.2
      rcases eq_or_lt_of_le h1' with h1 | h1
      · rw [h1, matchedAt hS hDa hlt hpos hik h1]
      rcases eq_or_lt_of_le h2' with h2 | h2
      · rw [h2, matchedAt hS.symm (hDa.symm hS) (by rwa [max_comm]) hpos (by omega) h2]
      exfalso
      obtain ⟨-, hN₁, hN₂⟩ := hηb y' (hmem y' le_rfl hy'a.le)
      have e1 := (hN₁ i hi).1 h1
      have e2 := (hN₂ i (by omega)).1 h2
      rcases hgt with h | h <;> linarith
    · rcases le_or_gt h a with h1 | h1
      · exact (hηb h (hmem h hh.1.le h1)).1
      · exact hDa.2 h ⟨h1, hh.2⟩
  have := csInf_le hbdd hy'S
  linarith

/-- **Multiple-well continuation, case 2** (claim 36). Two cells of the same combinatorial type
(`Similar`: same top, same number and types of nondegenerate critical points, same height order
of the pairwise distinct critical values) whose total actions agree just below `H` have the same
minimum value, the same total sublevel length at every height, and the same total action at
every height. -/
theorem multi_well_case_two (C₁ C₂ : Cell2) (hS : Similar C₁ C₂)
    (htop : ∃ ε > 0, ∀ h ∈ Ioo (C₁.H - ε) C₁.H, C₁.J h = C₂.J h) :
    C₁.m = C₂.m ∧ (∀ h, C₁.L h = C₂.L h) ∧ ∀ h, C₁.J h = C₂.J h :=
  Profile.conclude C₁.toProfile C₂.toProfile hS.H_eq (descent hS htop)

end PlasmaLean.Kinetic.MultiWell
