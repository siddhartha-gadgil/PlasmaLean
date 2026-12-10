/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The compression margin for thin conducting walls

The physical inputs are a lower bound on the full ideal energy and strong
surface compactness of normalized bad displacements onto the line spanned
by an invariant density. The consequences here use the actual surface L²
space and integrals. No mean-zero condition is imposed on displacements.
-/

public section
noncomputable section

namespace PlasmaLean.Stability.ThinSheetStability

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The constant test function on a finite-area sheet. -/
def unitLoad (μ : Measure X) [IsFiniteMeasure μ] : X →₂[μ] ℝ :=
  (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp _

/-- The physical area integral of a displacement is its L² pairing with one. -/
theorem inner_unitLoad (f : X →₂[μ] ℝ) :
    ⟪unitLoad μ, f⟫ = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hone := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [hone] with x hx
  change ⟪(unitLoad μ) x, f x⟫ = f x
  change (unitLoad μ) x = 1 at hx
  simp [hx]

omit [IsFiniteMeasure μ] in
/-- The squared norm is the integral of the squared real trace. -/
theorem integral_square (f : X →₂[μ] ℝ) :
    (∫ x, f x ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

omit [IsFiniteMeasure μ] in
/-- Every L² trace has an integrable squared amplitude. -/
theorem square_integrable (f : X →₂[μ] ℝ) : Integrable (fun x => f x ^ 2) μ := by
  simpa [Real.inner_apply, pow_two] using L2.integrable_inner (𝕜 := ℝ) f f

/-- Strong L² convergence on the measured sheet implies convergence of
the actual net normal displacements. -/
theorem integral_tendsto {ι : Type*} {l : Filter ι} {f : ι → X →₂[μ] ℝ} {g : X →₂[μ] ℝ}
    (h : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  simpa only [inner_unitLoad] using
    (tendsto_const_nhds (x := unitLoad μ)).inner (𝕜 := ℝ) h

/-- The squared L² norm of the constant surface test is the actual area. -/
theorem norm_sq_unitLoad : ‖unitLoad μ‖ ^ 2 = μ.real univ := by
  rw [← integral_square]
  have hone := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp
  calc
    (∫ x, unitLoad μ x ^ 2 ∂μ) = ∫ _ : X, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hone] with x hx
      change unitLoad μ x = 1 at hx
      simp [hx]
    _ = _ := by simp

/-- Quantitative mean error for arbitrary finite-area surface traces. -/
theorem integral_difference_bound (f g : X →₂[μ] ℝ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ Real.sqrt (μ.real univ) * ‖f - g‖ := by
  have hn : ‖unitLoad μ‖ = Real.sqrt (μ.real univ) := by
    rw [← norm_sq_unitLoad, Real.sqrt_sq (norm_nonneg _)]
  simpa only [inner_sub_right, inner_unitLoad, hn] using abs_real_inner_le_norm (unitLoad μ) (f - g)

/-- The net displacement scales linearly with a scalar mode coefficient. -/
theorem integral_smul_trace (c : ℝ) (f : X →₂[μ] ℝ) :
    (∫ x, (c • f) x ∂μ) = c * ∫ x, f x ∂μ := by
  rw [← inner_unitLoad, ← inner_unitLoad, real_inner_smul_right]

/-- Retain the compressive energy and bound the adverse interface term
by its uniform amplitude. Here K=γp, V is the core volume and D bounds
the negative part of the normal total-pressure derivative jump. -/
def lowerEnergy (K V D : ℝ) (f : X →₂[μ] ℝ) : ℝ :=
  K / V * (∫ x, f x ∂μ) ^ 2 - D * ∫ x, f x ^ 2 ∂μ

omit [IsFiniteMeasure μ] in
/-- A physical signed interface coefficient bounded below by -D gives
the stated lower bound, for the same displacement. -/
theorem lowerEnergy_le_of_surface_term (K V D : ℝ) (f : X →₂[μ] ℝ) (q : X → ℝ)
    (hbound : ∀ᵐ x ∂μ, -D ≤ q x) (hint : Integrable (fun x => q x * f x ^ 2) μ) :
    lowerEnergy K V D f ≤ K / V * (∫ x, f x ∂μ) ^ 2 + ∫ x, q x * f x ^ 2 ∂μ := by
  have h := integral_mono_ae ((square_integrable f).const_mul (-D)) hint
    (hbound.mono fun x hx => mul_le_mul_of_nonneg_right hx (sq_nonneg (f x)))
  rw [integral_const_mul] at h
  unfold lowerEnergy
  linarith

/-- Strong L² convergence passes the compression-minus-adverse lower
energy to its limit, including the unaveraged squared trace. -/
theorem lowerEnergy_tendsto {ι : Type*} {l : Filter ι} {f : ι → X →₂[μ] ℝ} {g : X →₂[μ] ℝ}
    (K V D : ℝ) (h : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => lowerEnergy K V D (f i)) l (𝓝 (lowerEnergy K V D g)) := by
  simpa only [lowerEnergy, integral_square] using
    (((integral_tendsto h).pow 2).const_mul (K / V)).sub ((h.norm.pow 2).const_mul D)

/-- On the limiting density line, the energy is homogeneous of degree two. -/
theorem lowerEnergy_smul (K V D c : ℝ) (ρ : X →₂[μ] ℝ) :
    lowerEnergy K V D (c • ρ) = c ^ 2 * lowerEnergy K V D ρ := by
  rw [lowerEnergy, lowerEnergy, integral_smul_trace, integral_square, integral_square,
    norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

/-- Positive adiabatic compression margin gives strictly positive energy
on the normalized limiting density line. -/
theorem density_line_positive {K V D c : ℝ} (ρ : X →₂[μ] ℝ) (hV : 0 < V)
    (margin : V * D * (∫ x, ρ x ^ 2 ∂μ) < K * (∫ x, ρ x ∂μ) ^ 2)
    (unit : ‖c • ρ‖ = 1) : 0 < lowerEnergy K V D (c • ρ) := by
  have hc : c ≠ 0 := by intro hz; simp [hz] at unit
  rw [lowerEnergy_smul]
  apply mul_pos (sq_pos_of_ne_zero hc)
  unfold lowerEnergy
  apply sub_pos.mpr
  rw [div_mul_eq_mul_div, lt_div_iff₀ hV]
  linarith only [margin]

/-- A normalized sequence converging strongly to a density multiple
eventually has strictly positive full energy whenever it obeys the
compression and signed-pressure lower bound. -/
theorem eventually_positive {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → X →₂[μ] ℝ}
    {energy : ι → ℝ} {c K V D : ℝ} (ρ : X →₂[μ] ℝ) (hV : 0 < V)
    (margin : V * D * (∫ x, ρ x ^ 2 ∂μ) < K * (∫ x, ρ x ∂μ) ^ 2)
    (unit : ∀ᶠ i in l, ‖f i‖ = 1) (compactLimit : Tendsto f l (𝓝 (c • ρ)))
    (lower : ∀ᶠ i in l, lowerEnergy K V D (f i) ≤ energy i) : ∀ᶠ i in l, 0 < energy i := by
  have hun : Tendsto (fun i => ‖f i‖) l (𝓝 1) :=
    tendsto_const_nhds.congr' (unit.mono fun _ hi => hi.symm)
  have hp := density_line_positive ρ hV margin (tendsto_nhds_unique compactLimit.norm hun)
  filter_upwards [(lowerEnergy_tendsto K V D compactLimit).eventually (eventually_gt_nhds hp),
    lower] with i hi he
  exact hi.trans_le he

/-- If every normalized sequence of bad displacements at positive gaps
tending to zero has a subsequence converging strongly to a scalar multiple
of ρ, then some positive gap threshold excludes all such bad displacements.
The bulk displacement type and the admissibility and energy can vary with gap. -/
theorem sufficiently_thin_positive {State : Type*} (ρ : X →₂[μ] ℝ) {K V D : ℝ}
    (hV : 0 < V) (margin : V * D * (∫ x, ρ x ^ 2 ∂μ) < K * (∫ x, ρ x ∂μ) ^ 2)
    (admissible : ℝ → State → Prop) (trace : ℝ → State → X →₂[μ] ℝ)
    (energy : ℝ → State → ℝ)
    (lower : ∀ h s, 0 < h → admissible h s → lowerEnergy K V D (trace h s) ≤ energy h s)
    (compactBad : ∀ (h : ℕ → ℝ) (s : ℕ → State), (∀ n, 0 < h n) →
      Tendsto h atTop (𝓝 0) →
      (∀ n, admissible (h n) (s n) ∧ ‖trace (h n) (s n)‖ = 1 ∧ energy (h n) (s n) ≤ 0) →
      ∃ (j : ℕ → ℕ) (c : ℝ), StrictMono j ∧
        Tendsto (fun n => trace (h (j n)) (s (j n))) atTop (𝓝 (c • ρ))) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ s, admissible h s → ‖trace h s‖ = 1 →
      0 < energy h s := by
  by_contra! bad
  have hn (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose h hpos hlt s hadm hunit hbad using fun n => bad _ (hn n)
  have hlim : Tendsto h atTop (𝓝 0) := squeeze_zero (fun n => (hpos n).le)
    (fun n => (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, c, _, hl⟩ := compactBad h s hpos hlim fun n => ⟨hadm n, hunit n, hbad n⟩
  have good := eventually_positive ρ hV margin
    (Eventually.of_forall fun n => hunit (j n)) hl
    (Eventually.of_forall fun n => lower _ _ (hpos (j n)) (hadm (j n)))
  obtain ⟨n, hgood⟩ := good.exists
  exact (hbad (j n)).not_gt hgood

/-- A prescribed margin per unit squared trace is retained if compactness
holds for all normalized states below that margin. This stronger hypothesis
covers sequences whose energies approach zero from above. -/
theorem sufficiently_thin_above_floor {State : Type*} (ρ : X →₂[μ] ℝ) {K V D floor : ℝ}
    (hV : 0 < V)
    (margin : V * (D + floor) * (∫ x, ρ x ^ 2 ∂μ) < K * (∫ x, ρ x ∂μ) ^ 2)
    (admissible : ℝ → State → Prop) (trace : ℝ → State → X →₂[μ] ℝ)
    (energy : ℝ → State → ℝ)
    (lower : ∀ h s, 0 < h → admissible h s → lowerEnergy K V D (trace h s) ≤ energy h s)
    (compactLow : ∀ (h : ℕ → ℝ) (s : ℕ → State), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      (∀ n, admissible (h n) (s n) ∧ ‖trace (h n) (s n)‖ = 1 ∧ energy (h n) (s n) ≤ floor) →
      ∃ (j : ℕ → ℕ) (c : ℝ), StrictMono j ∧
        Tendsto (fun n => trace (h (j n)) (s (j n))) atTop (𝓝 (c • ρ))) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ s, admissible h s → ‖trace h s‖ = 1 →
      floor < energy h s := by
  obtain ⟨δ, hδ, good⟩ := sufficiently_thin_positive ρ hV margin admissible trace
    (fun h s => energy h s - floor * ‖trace h s‖ ^ 2) (by
      intro h s hp ha
      have hl := lower h s hp ha
      simp only [lowerEnergy, integral_square] at hl ⊢
      linarith) (by
      intro h s hp ht bad
      apply compactLow h s hp ht
      intro n
      obtain ⟨ha, hu, he⟩ := bad n
      exact ⟨ha, hu, by simpa [hu, sub_nonpos] using he⟩)
  refine ⟨δ, hδ, fun h hp hlt s ha hu => ?_⟩
  simpa [hu, sub_pos] using good h hp hlt s ha hu

/-- Sharp bounded-density comparison: if m≤ρ≤M with positive m, the
ratio (∫ρ)²/∫ρ² is bounded below by surface area times 4mM/(m+M)². -/
theorem density_ratio_bound (ρ : X →₂[μ] ℝ) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (bounds : ∀ᵐ x ∂μ, m ≤ ρ x ∧ ρ x ≤ M) :
    4 * m * M * μ.real univ * (∫ x, ρ x ^ 2 ∂μ) ≤
      (m + M) ^ 2 * (∫ x, ρ x ∂μ) ^ 2 := by
  have hρ : Integrable (fun x => ρ x) μ := (Lp.memLp ρ).integrable (by norm_num)
  have pointwise := integral_mono_ae (square_integrable ρ)
    ((hρ.const_mul (m + M)).sub (integrable_const (m * M)))
    (bounds.mono fun x hx => by
      change ρ x ^ 2 ≤ (m + M) * ρ x - m * M
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)])
  simp only [Pi.sub_apply, integral_sub (hρ.const_mul (m + M)) (integrable_const (m * M)),
    integral_const_mul, integral_const, smul_eq_mul] at pointwise
  have hM := hm.trans_le hmM
  have harea : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  nlinarith only [mul_le_mul_of_nonneg_left pointwise
    (show 0 ≤ 4 * m * M * μ.real univ by positivity),
    sq_nonneg ((m + M) * (∫ x, ρ x ∂μ) - 2 * m * M * μ.real univ)]

/-- A certificate from pointwise density extrema and surface area,
without computing the profile integrals. -/
theorem margin_of_density_bounds (ρ : X →₂[μ] ℝ) {m M K V D : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hK : 0 ≤ K) (hne : 0 < ∫ x, ρ x ^ 2 ∂μ)
    (bounds : ∀ᵐ x ∂μ, m ≤ ρ x ∧ ρ x ≤ M)
    (test : V * D * (m + M) ^ 2 < K * (4 * m * M * μ.real univ)) :
    V * D * (∫ x, ρ x ^ 2 ∂μ) < K * (∫ x, ρ x ∂μ) ^ 2 := by
  have hM := hm.trans_le hmM
  apply (mul_lt_mul_iff_of_pos_right (show 0 < (m + M) ^ 2 by positivity)).mp
  nlinarith only [mul_lt_mul_of_pos_right test hne,
    mul_le_mul_of_nonneg_left (density_ratio_bound ρ hm hmM bounds) hK]

end PlasmaLean.Stability.ThinSheetStability
