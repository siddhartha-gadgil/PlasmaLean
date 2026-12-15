/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One voltage profile for a family of energy-barrier constraints (Q-38, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-38, pp. 5–6, assessed in N-220.

A constraint `(x, y, w)` asks for a voltage increase `Φ y − Φ x ≥ w` from flux `x` to flux `y`.
Slope edges `(x, y, −L|y − x|)` for all `x, y` encode `L`-Lipschitz continuity.

* `slope_feasible_iff`: an `L`-Lipschitz `Φ` with `Φ 0 = 0` meeting a (possibly infinite) set of
  constraints exists iff every finite directed cycle has nonpositive weight. Sufficiency takes
  `Φ y` to be the supremum of the weights of finite paths from `0` to `y`.
* `wall_constraint_pos`, `wall_constraint_neg`: the energy gap `H_wall − H_birth ≥ |q|δ`
  is the directed constraint `Φ y − Φ x ≥ (k₀ − k₁)/|q| + δ` for `q > 0`, the reversed edge for
  `q < 0`.
* `both_signs`: constraints for both signs on the same ordered fluxes force the two normalized
  deficits plus margins to sum to at most zero.
* `smooth_profile`, `smooth_strict`: convolving with a smooth probability kernel supported in
  `[−r, r]` keeps the Lipschitz constant, moves the profile by at most `L r`, and so preserves
  constraints with margin `δ > 2 L r`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Convolution

namespace PlasmaLean.Contract.VoltageGraph

/-- Edges of the constraint graph: the given constraints and all slope edges. -/
def Edge (E : Set (ℝ × ℝ × ℝ)) (L : ℝ) (x y w : ℝ) : Prop :=
  (x, y, w) ∈ E ∨ w = -L * |y - x|

/-- Finite directed paths from `x` to `y` of total weight `w`. -/
inductive Path (E : Set (ℝ × ℝ × ℝ)) (L : ℝ) : ℝ → ℝ → ℝ → Prop
  | nil (x : ℝ) : Path E L x x 0
  | snoc {x y z w w' : ℝ} : Path E L x y w → Edge E L y z w' → Path E L x z (w + w')

variable {E : Set (ℝ × ℝ × ℝ)} {L : ℝ}

/-- A profile meeting every constraint and `L`-Lipschitz. -/
def Feasible (E : Set (ℝ × ℝ × ℝ)) (L : ℝ) (Φ : ℝ → ℝ) : Prop :=
  (∀ x y, |Φ y - Φ x| ≤ L * |y - x|) ∧ ∀ p ∈ E, p.2.2 ≤ Φ p.2.1 - Φ p.1

/-- The cycle condition. -/
def CycleCondition (E : Set (ℝ × ℝ × ℝ)) (L : ℝ) : Prop := ∀ x w, Path E L x x w → w ≤ 0

theorem Path.weight_le {Φ : ℝ → ℝ} (hΦ : Feasible E L Φ) {x y w : ℝ} (h : Path E L x y w) :
    w ≤ Φ y - Φ x := by
  induction h with
  | nil => simp
  | @snoc y z w w' _ he ih =>
    rcases he with he | he
    · have := hΦ.2 _ he
      simp only at this
      linarith
    · have := hΦ.1 y z
      rw [he]
      linarith [neg_abs_le (Φ z - Φ y)]

theorem Path.single {x y w : ℝ} (h : Edge E L x y w) : Path E L x y w := by
  simpa using Path.snoc (Path.nil x) h

theorem Path.slope (x y : ℝ) : Path E L x y (-L * |y - x|) := Path.single (Or.inr rfl)

/-- **`slope_feasible_iff`.** A single `L`-Lipschitz voltage profile with `Φ 0 = 0` satisfying
the whole (possibly infinite) family of constraints exists iff every finite directed cycle has
nonpositive total weight. -/
theorem slope_feasible_iff :
    (∃ Φ, Feasible E L Φ ∧ Φ 0 = 0) ↔ CycleCondition E L := by
  constructor
  · rintro ⟨Φ, hΦ, -⟩ x w h
    simpa using h.weight_le hΦ
  intro hc
  -- weights of paths from `0` to `y`
  let S : ℝ → Set ℝ := fun y => {w | Path E L 0 y w}
  have hne (y : ℝ) : (S y).Nonempty := ⟨_, Path.slope 0 y⟩
  have hbdd (y : ℝ) : BddAbove (S y) := by
    refine ⟨L * |y|, fun w hw => ?_⟩
    have := hc 0 _ (Path.snoc hw (Or.inr rfl : Edge E L y 0 (-L * |0 - y|)))
    simp only [zero_sub, abs_neg] at this
    linarith
  let Φ : ℝ → ℝ := fun y => sSup (S y)
  have hedge {x y w' : ℝ} (he : Edge E L x y w') : Φ x + w' ≤ Φ y := by
    have : Φ x ≤ Φ y - w' := csSup_le (hne x) fun w hw => by
      have := le_csSup (hbdd y) (Path.snoc hw he)
      linarith
    linarith
  refine ⟨Φ, ⟨fun x y => abs_le.mpr ⟨?_, ?_⟩, fun p hp => ?_⟩, ?_⟩
  · have := hedge (Or.inr rfl : Edge E L x y (-L * |y - x|))
    linarith
  · have := hedge (Or.inr rfl : Edge E L y x (-L * |x - y|))
    rw [abs_sub_comm] at this
    linarith
  · have := hedge (Or.inl hp : Edge E L p.1 p.2.1 p.2.2)
    linarith
  · apply le_antisymm
    · exact csSup_le (hne 0) fun w hw => hc 0 w hw
    · exact le_csSup (hbdd 0) (Path.nil 0)

/-- Necessity in the form of a single cycle `x → y → x`. -/
theorem two_cycle {Φ : ℝ → ℝ} (hΦ : Feasible E L Φ) {x y a b : ℝ} (hxy : (x, y, a) ∈ E)
    (hyx : (y, x, b) ∈ E) : a + b ≤ 0 := by
  have h := (Path.snoc (Path.single (Or.inl hxy)) (Or.inl hyx) : Path E L x x (a + b))
  simpa using h.weight_le hΦ

/-! ### Energy barriers as constraints -/

/-- For `q > 0` the energy gap `H_wall − H_birth ≥ |q|δ` with `H = k + qΦ` is the directed
constraint from the birth flux `x` to the wall flux `y`. -/
theorem wall_constraint_pos {q k₀ k₁ δ Φx Φy : ℝ} (hq : 0 < q) :
    |q| * δ ≤ (k₁ + q * Φy) - (k₀ + q * Φx) ↔ (k₀ - k₁) / |q| + δ ≤ Φy - Φx := by
  rw [abs_of_pos hq, div_add' _ _ _ hq.ne', div_le_iff₀ hq]
  constructor <;> intro h <;> nlinarith

/-- For `q < 0` the energy gap is the reversed edge, from the wall flux `y` to the birth flux. -/
theorem wall_constraint_neg {q k₀ k₁ δ Φx Φy : ℝ} (hq : q < 0) :
    |q| * δ ≤ (k₁ + q * Φy) - (k₀ + q * Φx) ↔ (k₀ - k₁) / |q| + δ ≤ Φx - Φy := by
  have hq' : 0 < -q := neg_pos.mpr hq
  rw [abs_of_neg hq, div_add' _ _ _ hq'.ne', div_le_iff₀ hq']
  constructor <;> intro h <;> nlinarith

/-- **Both signs.** If a positive and a negative species have energy-barrier constraints on the
same ordered birth flux `x` and wall flux `y`, a shared profile forces the two normalized kinetic
deficits plus the two voltage margins to sum to at most zero. -/
theorem both_signs {Φ : ℝ → ℝ} {x y qp qn k₀ k₁ l₀ l₁ δp δn : ℝ} (hp : 0 < qp) (hn : qn < 0)
    (gp : |qp| * δp ≤ (k₁ + qp * Φ y) - (k₀ + qp * Φ x))
    (gn : |qn| * δn ≤ (l₁ + qn * Φ y) - (l₀ + qn * Φ x)) :
    ((k₀ - k₁) / |qp| + δp) + ((l₀ - l₁) / |qn| + δn) ≤ 0 := by
  have h1 := (wall_constraint_pos hp).mp gp
  have h2 := (wall_constraint_neg hn).mp gn
  linarith

/-! ### Smoothing -/

/-- **Smoothing.** Convolving an `L`-Lipschitz profile with a normalized smooth bump supported in
`[−r, r]` gives a `Cⁿ` profile, still `L`-Lipschitz, within `L r` of the original. This also
covers `L = 0`. -/
theorem smooth_profile {Φ : ℝ → ℝ} (hL : 0 ≤ L) (hΦ : ∀ x y, |Φ y - Φ x| ≤ L * |y - x|)
    {r : ℝ} (hr : 0 < r) (n : ℕ∞) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ n Ψ ∧ (∀ x y, |Ψ y - Ψ x| ≤ L * |y - x|) ∧
      ∀ x, |Ψ x - Φ x| ≤ L * r := by
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let k := φ.normed volume
  have hcont : Continuous Φ := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |Φ y - Φ x| ≤ L * |y - x| := hΦ x y
      _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := by field_simp
  let Ψ : ℝ → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ
  have hint (x : ℝ) : Integrable (fun t => k t * Φ (x - t)) := by
    have := (φ.hasCompactSupport_normed (μ := volume)).mul_right
      (f' := fun t => Φ (x - t))
    exact (φ.continuous_normed.mul (hcont.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport this
  have hΨ (x : ℝ) : Ψ x = ∫ t, k t * Φ (x - t) := by
    simp [Ψ, MeasureTheory.convolution_def]
  refine ⟨Ψ, ?_, fun x y => ?_, fun x => ?_⟩
  · exact (φ.hasCompactSupport_normed).contDiff_convolution_left _ φ.contDiff_normed
      hcont.locallyIntegrable
  · rw [hΨ, hΨ, ← integral_sub (hint y) (hint x)]
    have hb : ∀ t, ‖k t * Φ (y - t) - k t * Φ (x - t)‖ ≤ k t * (L * |y - x|) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
      gcongr
      · exact φ.nonneg_normed t
      · simpa using hΦ (x - t) (y - t)
    calc |∫ t, (k t * Φ (y - t) - k t * Φ (x - t))|
        ≤ ∫ t, k t * (L * |y - x|) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
            (Filter.Eventually.of_forall hb)
      _ = L * |y - x| := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · have := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := L * r)
      hcont.aestronglyMeasurable fun y hy => by
        rw [Real.dist_eq]
        refine (hΦ x y).trans ?_
        rw [Metric.mem_ball, Real.dist_eq] at hy
        exact mul_le_mul_of_nonneg_left hy.le hL
    rwa [Real.dist_eq] at this

/-- Constraints met with a uniform margin `δ > 2 L r` hold strictly after smoothing. -/
theorem smooth_strict {Φ Ψ : ℝ → ℝ} {r δ : ℝ} (hδ : 2 * L * r < δ)
    (hΨ : ∀ x, |Ψ x - Φ x| ≤ L * r) {x y w : ℝ} (h : w + δ ≤ Φ y - Φ x) :
    w < Ψ y - Ψ x := by
  have h1 := abs_le.mp (hΨ x)
  have h2 := abs_le.mp (hΨ y)
  linarith [h1.1, h1.2, h2.1, h2.2]

end PlasmaLean.Contract.VoltageGraph
