/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MultiWell
public import PlasmaLean.Theory.Kinetic.ParityGerm

/-!
# Cells with distinct critical values (Q-37(b), claim 36 case 2, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "A multiple-well result", case 2:
"Interior critical values within each cell are pairwise distinct ... Unequal minima within a
cell are allowed."

A `Cell2` is an analytic profile on `[lo, hi]` with critical points
`lo = s 0 < s 1 < ... < s k < s (k + 1) = hi` (`k` odd): odd indices are nondegenerate minima,
even interior indices nondegenerate maxima, `b` decreases on `[s i, s (i + 1)]` for even `i`,
increases for odd `i`, and the interior critical values `v i = b (s i)` are pairwise distinct.

* `σ i`: the inverse branch of `b` on the monotone segment `[s i, s (i + 1)]`;
  `σ_analyticAt`: analytic at every height strictly between the end values.
* `MorseData`: a Morse coordinate `g` at `s j` with `b (g u) = v j + κ u²`
  (`κ = 1` at a minimum, `κ = -1` at a maximum); `MorseData.σ_left`, `MorseData.σ_right`:
  the two branches meeting at `s j` are `g (∓√t)` at height `v j + κ t`.
* `MorseData.split`: **the total action at the event height is an analytic remainder plus the
  window `∫_{-ρ}^{ρ} √(2(h − v j − κ u²)) g'(u) du`**, for every small `ρ`.
* `J_analyticAt_regular`: the total action is analytic at every height below `H` that is not a
  critical value.
* `exists_min_eq_m`: the minimum value `m` is the value at an odd index.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real MeasureTheory
open scoped Interval

namespace PlasmaLean.Kinetic.MultiWell

/-- A cell for case 2 of claim 36: an analytic profile with finitely many nondegenerate
critical points, alternately maxima and minima, with pairwise distinct interior critical
values. -/
structure Cell2 extends Profile where
  k : ℕ
  s : ℕ → ℝ
  k_odd : Odd k
  s_zero : s 0 = lo
  s_last : s (k + 1) = hi
  s_lt : ∀ i ≤ k, s i < s (i + 1)
  dec : ∀ i ≤ k, Even i → ∀ x ∈ Ioo (s i) (s (i + 1)), deriv b x < 0
  inc : ∀ i ≤ k, Odd i → ∀ x ∈ Ioo (s i) (s (i + 1)), 0 < deriv b x
  crit : ∀ i, 1 ≤ i → i ≤ k → deriv b (s i) = 0
  nondeg_min : ∀ i ≤ k, Odd i → 0 < deriv (deriv b) (s i)
  nondeg_max : ∀ i, 1 ≤ i → i ≤ k → Even i → deriv (deriv b) (s i) < 0
  distinct : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → b (s i) = b (s j) → i = j

namespace Cell2

variable (C : Cell2)

/-- The critical values (and `H` at the two ends). -/
def v (i : ℕ) : ℝ := C.b (C.s i)

theorem s_le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k + 1) : C.s i ≤ C.s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (C.s_lt n (by omega)).le

theorem s_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ C.k + 1) : C.s i < C.s j :=
  (C.s_lt i (by omega)).trans_le (C.s_le_of_le hij hj)

theorem s_mem {i : ℕ} (hi : i ≤ C.k + 1) : C.s i ∈ Icc C.lo C.hi :=
  ⟨C.s_zero ▸ C.s_le_of_le (Nat.zero_le i) hi, C.s_last ▸ C.s_le_of_le hi le_rfl⟩

theorem s_mem_Ioo {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ C.k) : C.s i ∈ Ioo C.lo C.hi :=
  ⟨C.s_zero ▸ C.s_lt_of_lt (by omega) (by omega), C.s_last ▸ C.s_lt_of_lt (by omega) le_rfl⟩

theorem seg_sub {i : ℕ} (hi : i ≤ C.k) : Icc (C.s i) (C.s (i + 1)) ⊆ Icc C.lo C.hi :=
  fun _ hx => ⟨(C.s_mem (by omega)).1.trans hx.1, hx.2.trans (C.s_mem (by omega)).2⟩

theorem v_zero : C.v 0 = C.H := by rw [v, C.s_zero, C.b_lo]

theorem v_last : C.v (C.k + 1) = C.H := by rw [v, C.s_last, C.b_hi]

theorem v_lt_H {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ C.k) : C.v i < C.H :=
  C.lt_H _ (C.s_mem_Ioo h1 hi)

theorem v_le_H {i : ℕ} (hi : i ≤ C.k + 1) : C.v i ≤ C.H := C.le_H (C.s_mem hi)

theorem continuousOn_seg {i : ℕ} (hi : i ≤ C.k) :
    ContinuousOn C.b (Icc (C.s i) (C.s (i + 1))) :=
  C.continuousOn_b.mono (C.seg_sub hi)

theorem anti_seg {i : ℕ} (hi : i ≤ C.k) (he : Even i) :
    StrictAntiOn C.b (Icc (C.s i) (C.s (i + 1))) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (C.continuousOn_seg hi) fun x hx => by
    rw [interior_Icc] at hx; exact C.dec i hi he x hx

theorem mono_seg {i : ℕ} (hi : i ≤ C.k) (ho : Odd i) :
    StrictMonoOn C.b (Icc (C.s i) (C.s (i + 1))) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (C.continuousOn_seg hi) fun x hx => by
    rw [interior_Icc] at hx; exact C.inc i hi ho x hx

theorem injOn_seg {i : ℕ} (hi : i ≤ C.k) : InjOn C.b (Icc (C.s i) (C.s (i + 1))) := by
  rcases Nat.even_or_odd i with he | ho
  · exact (C.anti_seg hi he).injOn
  · exact (C.mono_seg hi ho).injOn

theorem deriv_ne_seg {i : ℕ} (hi : i ≤ C.k) {x : ℝ} (hx : x ∈ Ioo (C.s i) (C.s (i + 1))) :
    deriv C.b x ≠ 0 := by
  rcases Nat.even_or_odd i with he | ho
  · exact (C.dec i hi he x hx).ne
  · exact (C.inc i hi ho x hx).ne'

theorem v_succ_lt {i : ℕ} (hi : i ≤ C.k) (he : Even i) : C.v (i + 1) < C.v i :=
  C.anti_seg hi he ⟨le_rfl, (C.s_lt i hi).le⟩ ⟨(C.s_lt i hi).le, le_rfl⟩ (C.s_lt i hi)

theorem v_lt_succ {i : ℕ} (hi : i ≤ C.k) (ho : Odd i) : C.v i < C.v (i + 1) :=
  C.mono_seg hi ho ⟨le_rfl, (C.s_lt i hi).le⟩ ⟨(C.s_lt i hi).le, le_rfl⟩ (C.s_lt i hi)

theorem v_inj {i j : ℕ} (h1 : 1 ≤ i) (hi : i ≤ C.k) (h1' : 1 ≤ j) (hj : j ≤ C.k)
    (h : C.v i = C.v j) : i = j :=
  C.distinct i j h1 hi h1' hj h

/-! ### Locating points -/

theorem locate {x : ℝ} (hx : x ∈ Icc C.lo C.hi) :
    ∃ i ≤ C.k, x ∈ Icc (C.s i) (C.s (i + 1)) := by
  have key : ∀ n ≤ C.k, x ≤ C.s (n + 1) → ∃ i ≤ n, x ∈ Icc (C.s i) (C.s (i + 1)) := by
    intro n
    induction n with
    | zero => intro _ h; exact ⟨0, le_rfl, by rw [C.s_zero]; exact hx.1, h⟩
    | succ n ih =>
      intro hn h
      rcases le_or_gt x (C.s (n + 1)) with h' | h'
      · obtain ⟨i, hi, hm⟩ := ih (by omega) h'
        exact ⟨i, by omega, hm⟩
      · exact ⟨n + 1, le_rfl, h'.le, h⟩
  obtain ⟨i, hi, hm⟩ := key C.k le_rfl (by rw [C.s_last]; exact hx.2)
  exact ⟨i, hi, hm⟩

/-- Away from the critical points the derivative does not vanish. -/
theorem deriv_ne_of_ne {x : ℝ} (hx : x ∈ Icc C.lo C.hi) (hne : ∀ i ≤ C.k + 1, x ≠ C.s i) :
    deriv C.b x ≠ 0 := by
  obtain ⟨i, hi, hm⟩ := C.locate hx
  exact C.deriv_ne_seg hi ⟨lt_of_le_of_ne hm.1 (hne i (by omega)).symm,
    lt_of_le_of_ne hm.2 (hne (i + 1) (by omega))⟩

/-- A point at a height that is not a critical value is a regular point. -/
theorem deriv_ne_of_level {x y : ℝ} (hx : x ∈ Icc C.lo C.hi) (hyH : y ≠ C.H)
    (hbx : C.b x = y) (hreg : ∀ i, 1 ≤ i → i ≤ C.k → x = C.s i → C.v i ≠ y) :
    deriv C.b x ≠ 0 := by
  refine C.deriv_ne_of_ne hx fun i hi he => ?_
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; rw [he, C.s_zero, C.b_lo] at hbx; exact hyH hbx.symm
  rcases eq_or_lt_of_le hi with hl | hl
  · rw [he, hl, C.s_last, C.b_hi] at hbx; exact hyH hbx.symm
  exact hreg i hpos (by omega) he (by rw [v, ← he, hbx])

/-- **The minimum value is a critical value at an odd index.** -/
theorem exists_min_eq_m : ∃ j ≤ C.k, Odd j ∧ C.v j = C.m := by
  obtain ⟨x, hx, hbx⟩ := C.m_attained
  by_cases hcrit : ∃ i ≤ C.k + 1, x = C.s i
  · obtain ⟨i, hi, rfl⟩ := hcrit
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [C.s_zero, C.b_lo] at hbx; exact absurd hbx C.m_lt_H.ne'
    rcases eq_or_lt_of_le hi with hl | hl
    · rw [hl, C.s_last, C.b_hi] at hbx; exact absurd hbx C.m_lt_H.ne'
    rcases Nat.even_or_odd i with he | ho
    · have h1 := C.v_succ_lt (i := i) (by omega) he
      have h2 := C.m_le _ (C.s_mem (i := i + 1) (by omega))
      unfold v at h1; rw [hbx] at h1; exact absurd h1 (not_lt.mpr h2)
    · exact ⟨i, by omega, ho, hbx⟩
  · have hcrit : ∀ i ≤ C.k + 1, x ≠ C.s i := fun i hi e => hcrit ⟨i, hi, e⟩
    exfalso
    obtain ⟨i, hi, hm⟩ := C.locate hx
    have hxo : x ∈ Ioo (C.s i) (C.s (i + 1)) := ⟨lt_of_le_of_ne hm.1 (hcrit i (by omega)).symm,
      lt_of_le_of_ne hm.2 (hcrit (i + 1) (by omega))⟩
    have hmin : IsLocalMin C.b x := by
      have hsub : Ioo (C.s i) (C.s (i + 1)) ⊆ Icc C.lo C.hi :=
        Ioo_subset_Icc_self.trans (C.seg_sub hi)
      filter_upwards [Ioo_mem_nhds hxo.1 hxo.2] with y hy
      rw [hbx]; exact C.m_le y (hsub hy)
    exact C.deriv_ne_seg hi hxo hmin.deriv_eq_zero

/-! ### Inverse branches -/

/-- The inverse branch on the monotone segment `[s i, s (i + 1)]`. -/
def σ (i : ℕ) (h : ℝ) : ℝ := Function.invFunOn C.b (Icc (C.s i) (C.s (i + 1))) h

theorem σ_eq {i : ℕ} (hi : i ≤ C.k) {x : ℝ} (hx : x ∈ Icc (C.s i) (C.s (i + 1))) :
    C.σ i (C.b x) = x := by
  have hex : ∃ y ∈ Icc (C.s i) (C.s (i + 1)), C.b y = C.b x := ⟨x, hx, rfl⟩
  exact C.injOn_seg hi (Function.invFunOn_mem hex) hx (Function.invFunOn_eq hex)

/-- **The branches are analytic** at heights strictly between the end values. -/
theorem σ_analyticAt {i : ℕ} (hi : i ≤ C.k) {h : ℝ} (hh : h ∈ uIcc (C.v i) (C.v (i + 1)))
    (h1 : h ≠ C.v i) (h2 : h ≠ C.v (i + 1)) : AnalyticAt ℝ (C.σ i) h := by
  have hex : ∃ x ∈ Icc (C.s i) (C.s (i + 1)), C.b x = h := by
    have := intermediate_value_uIcc (a := C.s i) (b := C.s (i + 1)) (f := C.b)
      (by rw [uIcc_of_le (C.s_lt i hi).le]; exact C.continuousOn_seg hi) hh
    obtain ⟨x, hx, hbx⟩ := this
    rw [uIcc_of_le (C.s_lt i hi).le] at hx
    exact ⟨x, hx, hbx⟩
  obtain ⟨x, hx, rfl⟩ := hex
  have hxo : x ∈ Ioo (C.s i) (C.s (i + 1)) :=
    ⟨lt_of_le_of_ne hx.1 fun e => h1 (by rw [v, e]),
      lt_of_le_of_ne hx.2 fun e => h2 (by rw [v, e])⟩
  obtain ⟨g, hga, hgx, hgr, -, -⟩ := MorseCoordinate.exists_analytic_inverse
    (C.analytic x (C.seg_sub hi hx)) (C.deriv_ne_seg hi hxo)
  refine hga.congr ?_
  have hgc : Tendsto g (𝓝 (C.b x)) (𝓝 x) := by
    have := hga.continuousAt.tendsto; rwa [hgx] at this
  filter_upwards [hgr, hgc (Ioo_mem_nhds hxo.1 hxo.2)] with y hy1 hy2
  have := C.σ_eq hi (Ioo_subset_Icc_self hy2)
  rw [hy1] at this
  exact this.symm

/-! ### Morse coordinates at the critical points -/

/-- A Morse coordinate at the critical point `s j`: `b (g u) = v j + κ u²` on `(-ε, ε)`. -/
structure MorseData (j : ℕ) (κ : ℝ) where
  g : ℝ → ℝ
  ε : ℝ
  ε_pos : 0 < ε
  j_pos : 1 ≤ j
  j_le : j ≤ C.k
  analytic0 : AnalyticAt ℝ g 0
  g0 : g 0 = C.s j
  deriv_pos : 0 < deriv g 0
  near : ∀ u ∈ Ioo (-ε) ε, AnalyticAt ℝ g u ∧ 0 < deriv g u ∧
    g u ∈ Ioo (C.s (j - 1)) (C.s (j + 1)) ∧ C.b (g u) = C.v j + κ * u ^ 2

private theorem exists_morseData_of {j : ℕ} {κ : ℝ} (hj1 : 1 ≤ j) (hjk : j ≤ C.k)
    {g : ℝ → ℝ} (hga : AnalyticAt ℝ g 0) (hg0 : g 0 = C.s j) (hgd : 0 < deriv g 0)
    (hgb : ∀ᶠ u in 𝓝 0, C.b (g u) = C.v j + κ * u ^ 2) : Nonempty (C.MorseData j κ) := by
  have hgt : Tendsto g (𝓝 0) (𝓝 (C.s j)) := hg0 ▸ hga.continuousAt.tendsto
  have hjm : C.s (j - 1) < C.s j := C.s_lt_of_lt (by omega) (by omega)
  have hjp : C.s j < C.s (j + 1) := C.s_lt j hjk
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), AnalyticAt ℝ g u ∧ 0 < deriv g u ∧
      g u ∈ Ioo (C.s (j - 1)) (C.s (j + 1)) ∧ C.b (g u) = C.v j + κ * u ^ 2 :=
    hga.eventually_analyticAt.and ((hga.deriv.continuousAt.eventually (lt_mem_nhds hgd)).and
      ((hgt.eventually (Ioo_mem_nhds hjm hjp)).and hgb))
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  exact ⟨⟨g, ε, hε, hj1, hjk, hga, hg0, hgd, fun u hu => hP u (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hu)⟩⟩

/-- A Morse coordinate at a minimum. -/
theorem exists_morseData_min {j : ℕ} (hjk : j ≤ C.k) (ho : Odd j) :
    Nonempty (C.MorseData j 1) := by
  have hj1 : 1 ≤ j := ho.pos
  obtain ⟨g, hga, hg0, hgd, hgb⟩ := ParityGerm.morse_coordinate_min
    (C.analytic _ (C.s_mem (by omega))) (C.crit j hj1 hjk) (C.nondeg_min j hjk ho)
  exact C.exists_morseData_of hj1 hjk hga hg0 hgd (hgb.mono fun u hu => by rw [hu, v, one_mul])

/-- A Morse coordinate at a maximum. -/
theorem exists_morseData_max {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ C.k) (he : Even j) :
    Nonempty (C.MorseData j (-1)) := by
  obtain ⟨g, hga, hg0, hgd, hgb⟩ := MorseCoordinate.morse_coordinate
    (C.analytic _ (C.s_mem (by omega))) (C.crit j hj1 hjk) (C.nondeg_max j hj1 hjk he)
  exact C.exists_morseData_of hj1 hjk hga hg0 hgd (hgb.mono fun u hu => by
    rw [hu, v]; ring)

namespace MorseData

variable {C} {j : ℕ} {κ : ℝ} (D : C.MorseData j κ)

theorem mono : StrictMonoOn D.g (Ioo (-D.ε) D.ε) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun u hu => (D.near u hu).1.continuousAt.continuousWithinAt) fun u hu => by
      rw [interior_Ioo] at hu; exact (D.near u hu).2.1

theorem mem_left {u : ℝ} (hu : u ∈ Ioc (-D.ε) 0) :
    D.g u ∈ Icc (C.s (j - 1)) (C.s (j - 1 + 1)) := by
  have hj : j - 1 + 1 = j := Nat.sub_add_cancel D.j_pos
  rw [hj]
  have h0 : (0 : ℝ) ∈ Ioo (-D.ε) D.ε := ⟨by linarith [D.ε_pos], D.ε_pos⟩
  have hu' : u ∈ Ioo (-D.ε) D.ε := ⟨hu.1, by linarith [hu.2, D.ε_pos]⟩
  refine ⟨(D.near u hu').2.2.1.1.le, ?_⟩
  rw [← D.g0]
  exact D.mono.monotoneOn hu' h0 hu.2

theorem mem_right {u : ℝ} (hu : u ∈ Ico 0 D.ε) : D.g u ∈ Icc (C.s j) (C.s (j + 1)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-D.ε) D.ε := ⟨by linarith [D.ε_pos], D.ε_pos⟩
  have hu' : u ∈ Ioo (-D.ε) D.ε := ⟨by linarith [hu.1, D.ε_pos], hu.2⟩
  refine ⟨?_, (D.near u hu').2.2.1.2.le⟩
  rw [← D.g0]
  exact D.mono.monotoneOn h0 hu' hu.1

private theorem sqrt_lt {t : ℝ} (ht : t ∈ Ioo 0 (D.ε ^ 2)) : √t < D.ε := by
  rw [Real.sqrt_lt' D.ε_pos]; exact ht.2

/-- The branch arriving at `s j` from the left is `g (-√t)` at height `v j + κ t`. -/
theorem σ_left {t : ℝ} (ht : t ∈ Ioo 0 (D.ε ^ 2)) :
    C.σ (j - 1) (C.v j + κ * t) = D.g (-√t) := by
  have hst := D.sqrt_lt ht
  have hmem : -√t ∈ Ioc (-D.ε) 0 := ⟨by linarith, by linarith [Real.sqrt_nonneg t]⟩
  have hb := (D.near (-√t) ⟨hmem.1, by linarith [Real.sqrt_nonneg t, D.ε_pos]⟩).2.2.2
  rw [neg_sq, Real.sq_sqrt ht.1.le] at hb
  rw [← hb]
  exact C.σ_eq (by have := D.j_le; omega) (D.mem_left hmem)

/-- The branch leaving `s j` to the right is `g (√t)` at height `v j + κ t`. -/
theorem σ_right {t : ℝ} (ht : t ∈ Ioo 0 (D.ε ^ 2)) :
    C.σ j (C.v j + κ * t) = D.g (√t) := by
  have hst := D.sqrt_lt ht
  have hmem : √t ∈ Ico 0 D.ε := ⟨Real.sqrt_nonneg t, hst⟩
  have hb := (D.near (√t) ⟨by linarith [Real.sqrt_nonneg t, D.ε_pos], hst⟩).2.2.2
  rw [Real.sq_sqrt ht.1.le] at hb
  rw [← hb]
  exact C.σ_eq D.j_le (D.mem_right hmem)

/-- The derivative of the Morse coordinate is analytic at `0`. -/
theorem deriv_analyticAt : AnalyticAt ℝ (deriv D.g) 0 := D.analytic0.deriv

theorem continuousOn_deriv {ρ : ℝ} (hρ : ρ < D.ε) : ContinuousOn (deriv D.g) (Icc (-ρ) ρ) :=
  fun u hu => (D.near u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1.deriv.continuousAt
    |>.continuousWithinAt

/-- **Splitting the total action at an event height.** For every `ρ ∈ (0, ε)` the total action
is an analytic remainder plus the Morse window. -/
theorem split (hκ : κ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ < D.ε) :
    AnalyticAt ℝ (fun h => piece C.b C.lo (D.g (-ρ)) h + piece C.b (D.g ρ) C.hi h) (C.v j) ∧
    ∀ h, C.J h = (piece C.b C.lo (D.g (-ρ)) h + piece C.b (D.g ρ) C.hi h) +
      ∫ u in -ρ..ρ, √(2 * (h - C.v j - κ * u ^ 2)) * deriv D.g u := by
  have hj1 := D.j_pos
  have hjk := D.j_le
  have hQ : ∀ u ∈ Icc (-ρ) ρ, AnalyticAt ℝ D.g u ∧ 0 < deriv D.g u ∧
      D.g u ∈ Ioo (C.s (j - 1)) (C.s (j + 1)) ∧ C.b (D.g u) = C.v j + κ * u ^ 2 :=
    fun u hu => D.near u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmemρ : ρ ∈ Icc (-ρ) ρ := ⟨by linarith, le_rfl⟩
  have hmemρ' : -ρ ∈ Icc (-ρ) ρ := ⟨le_rfl, by linarith⟩
  have hIoo : Ioo (C.s (j - 1)) (C.s (j + 1)) ⊆ Icc C.lo C.hi := fun x hx =>
    ⟨(C.s_mem (i := j - 1) (by omega)).1.trans hx.1.le,
      hx.2.le.trans (C.s_mem (i := j + 1) (by omega)).2⟩
  have hgl : D.g (-ρ) < C.s j := by
    rw [← D.g0]
    exact D.mono ⟨by linarith, by linarith⟩ ⟨by linarith, D.ε_pos⟩ (by linarith)
  have hgr : C.s j < D.g ρ := by
    rw [← D.g0]
    exact D.mono ⟨by linarith, D.ε_pos⟩ ⟨by linarith, hρε⟩ hρ
  have hlo : C.lo ≤ D.g (-ρ) := (hIoo (hQ _ hmemρ').2.2.1).1
  have hhi : D.g ρ ≤ C.hi := (hIoo (hQ _ hmemρ).2.2.1).2
  have hvH : C.v j ≠ C.H := (C.v_lt_H hj1 hjk).ne
  have hκρ : κ * ρ ^ 2 ≠ 0 := mul_ne_zero hκ (pow_ne_zero 2 hρ.ne')
  -- the regular remainder
  have hreg : ∀ x ∈ Icc C.lo C.hi, x ≠ C.s j → C.b x = C.v j → deriv C.b x ≠ 0 := by
    intro x hx hxs hbx
    refine C.deriv_ne_of_level hx hvH hbx fun i hi1 hik hxi hvi => hxs ?_
    rw [hxi, C.v_inj hi1 hik hj1 hjk hvi]
  have hleft : AnalyticAt ℝ (piece C.b C.lo (D.g (-ρ))) (C.v j) := by
    refine piece_analyticAt_regular hlo
      (fun x hx => C.analytic x ⟨hx.1, hx.2.trans (hgl.le.trans (C.s_mem (by omega)).2)⟩)
      (by rw [C.b_lo]; exact hvH.symm) ?_ fun x hx hbx => ?_
    · rw [(hQ _ hmemρ').2.2.2]; intro e; exact hκρ (by rw [neg_sq] at e; linarith)
    · exact hreg x ⟨hx.1, hx.2.trans (hgl.le.trans (C.s_mem (by omega)).2)⟩
        (by linarith [hx.2]) hbx
  have hright : AnalyticAt ℝ (piece C.b (D.g ρ) C.hi) (C.v j) := by
    refine piece_analyticAt_regular hhi
      (fun x hx => C.analytic x ⟨(C.s_mem (i := j) (by omega)).1.trans (hgr.le.trans hx.1),
        hx.2⟩) ?_ (by rw [C.b_hi]; exact hvH.symm) fun x hx hbx => ?_
    · rw [(hQ _ hmemρ).2.2.2]; intro e; exact hκρ (by linarith)
    · exact hreg x ⟨(C.s_mem (i := j) (by omega)).1.trans (hgr.le.trans hx.1), hx.2⟩
        (by linarith [hx.1]) hbx
  refine ⟨hleft.add hright, fun h => ?_⟩
  -- the window, by the substitution `s = g u`
  have hmid : piece C.b (D.g (-ρ)) (D.g ρ) h =
      ∫ u in -ρ..ρ, √(2 * (h - C.v j - κ * u ^ 2)) * deriv D.g u := by
    have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := -ρ) (b := ρ) (f := D.g)
      (f' := deriv D.g) (g := fun s => √(2 * (h - C.b s)))
      (by rw [uIcc_of_le (by linarith)]
          exact fun u hu => (hQ u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hu
        exact (hQ u (Ioo_subset_Icc_self hu)).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (by rw [uIcc_of_le (by linarith)]; exact D.continuousOn_deriv hρε)
      (by
        rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le (by linarith)] at hu
        have hs := hIoo (hQ u hu).2.2.1
        exact ((continuousAt_const.mul (continuousAt_const.sub
          (C.analytic _ hs).continuousAt)).sqrt).continuousWithinAt)
    rw [piece, ← hsub]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [Function.comp_apply, (hQ u hu).2.2.2]
    ring_nf
  have hc : ContinuousOn C.b (uIcc C.lo C.hi) := by
    rw [uIcc_of_le C.lo_lt.le]; exact C.continuousOn_b
  have hρl : D.g (-ρ) ≤ D.g ρ := by linarith
  have e1 := piece_add hc (by rw [uIcc_of_le C.lo_lt.le]; exact ⟨hlo, by linarith⟩) h
  have e2 := piece_add (hc.mono (uIcc_subset_uIcc (by rw [uIcc_of_le C.lo_lt.le]; exact ⟨hlo, by
      linarith⟩) right_mem_uIcc)) (by rw [uIcc_of_le (by linarith)]; exact ⟨hρl, hhi⟩) h
  rw [C.J_eq_piece, ← e1, ← e2, hmid]
  ring

end MorseData

/-! ### Regular heights -/

/-- **At a height below `H` that is not a critical value the total action is analytic.** -/
theorem J_analyticAt_regular {y : ℝ} (hyH : y ≠ C.H)
    (hreg : ∀ i, 1 ≤ i → i ≤ C.k → C.v i ≠ y) : AnalyticAt ℝ C.J y := by
  refine (piece_analyticAt_regular C.lo_lt.le C.analytic (by rw [C.b_lo]; exact hyH.symm)
    (by rw [C.b_hi]; exact hyH.symm) fun x hx hbx =>
      C.deriv_ne_of_level hx hyH hbx fun i hi1 hik _ => hreg i hi1 hik).congr
    (Eventually.of_forall fun h => (C.J_eq_piece h).symm)

/-- Near any height, each critical value stays on its side. -/
theorem eventually_sides (y : ℝ) :
    ∀ᶠ h in 𝓝 y, ∀ i ≤ C.k + 1, (C.v i < y → C.v i < h) ∧ (y < C.v i → h < C.v i) := by
  have : ∀ᶠ h in 𝓝 y, ∀ i ∈ Finset.range (C.k + 2),
      (C.v i < y → C.v i < h) ∧ (y < C.v i → h < C.v i) := by
    rw [eventually_all_finset]
    intro i _
    refine Eventually.and ?_ ?_
    · by_cases hi : C.v i < y
      · filter_upwards [lt_mem_nhds hi] with h hh using fun _ => hh
      · exact Eventually.of_forall fun _ h => absurd h hi
    · by_cases hi : y < C.v i
      · filter_upwards [gt_mem_nhds hi] with h hh using fun _ => hh
      · exact Eventually.of_forall fun _ h => absurd h hi
  filter_upwards [this] with h hh i hi
  exact hh i (Finset.mem_range.mpr (by omega))

end Cell2

end PlasmaLean.Kinetic.MultiWell
