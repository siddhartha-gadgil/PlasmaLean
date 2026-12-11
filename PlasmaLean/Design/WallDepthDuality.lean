/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CanonicalBelt
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Simultaneous depth constraints for a specular wall distribution

The two momentum bands below satisfy each individual depth test on
one or the other band, but admit a strictly positive two-depth separator.
-/

public section
noncomputable section
namespace PlasmaLean.Design.WallDepthDuality
open Set

/-- All closed depth tests on a compact collection of distributions are
jointly feasible precisely when each finite group is jointly feasible. -/
theorem compact_feasibility {E ι : Type*} [TopologicalSpace E] {data : Set E}
    (compact : IsCompact data) (stress : ι → E → ℝ) (cont : ∀ i, Continuous (stress i)) :
    (∃ f ∈ data, ∀ i, stress i f ≤ 0) ↔
      ∀ tests : Finset ι, ∃ f ∈ data, ∀ i ∈ tests, stress i f ≤ 0 := by
  constructor
  · rintro ⟨f, hf, hall⟩ tests
    exact ⟨f, hf, fun i _ => hall i⟩
  · intro finite
    let test := fun i => {f | stress i f ≤ 0}
    have closed : ∀ i, IsClosed (test i) := fun i => isClosed_le (cont i) continuous_const
    have ok : ∀ t : Finset ι, (data ∩ ⋂ i ∈ t, test i).Nonempty := by
      intro t
      obtain ⟨f, hf, h⟩ := finite t
      exact ⟨f, hf, by simpa [test] using h⟩
    obtain ⟨f, hf, h⟩ := compact.inter_iInter_nonempty test closed ok
    exact ⟨f, hf, by simpa [test] using h⟩

/-- Strong separation in finite readout space gives a strict exclusion
even if a feasible inequality would be saturated. The downward coordinates
are negated when expressing the dual as a lower bound on cost. -/
theorem finite_separation {ι : Type*} {actual target : Set (ι → ℝ)}
    (hc : Convex ℝ actual) (hk : IsCompact actual) (tc : Convex ℝ target)
    (tk : IsClosed target) :
    Disjoint actual target ↔ ∃ (L : StrongDual ℝ (ι → ℝ)) (u v : ℝ),
      (∀ x ∈ actual, L x < u) ∧ u < v ∧ ∀ y ∈ target, v < L y := by
  constructor
  · exact geometric_hahn_banach_compact_closed hc hk tc tk
  · rintro ⟨L, u, v, ha, gap, ht⟩
    exact disjoint_left.mpr fun _ hx hy => lt_asymm (ha _ hx) (gap.trans (ht _ hy))

/-- A linear certificate bounded above on an upper-limit target must put
a nonnegative coefficient on that coordinate, since it can decrease without limit. -/
theorem upper_weight_nonneg {weight base bound : ℝ}
    (below : ∀ r : ℝ, 0 ≤ r → base - r * weight ≤ bound) : 0 ≤ weight := by
  by_contra! neg
  have positiveDen : 0 < -weight := neg_pos.mpr neg
  let r := (|bound - base| + 1) / (-weight)
  have pos : 0 ≤ r := div_nonneg (by positivity) positiveDen.le
  have prod : r * weight = -(|bound - base| + 1) := by
    dsimp [r]
    field_simp [ne_of_lt neg]
  have cmp := below r pos
  rw [prod] at cmp
  linarith [le_abs_self (bound - base)]

/-- On a cap box the exact minimum pointwise is attained by occupying
the negative-cost set. -/
theorem box_lower (cost f g : ℝ) (pos : 0 ≤ f) (cap : f ≤ g) :
    g * min cost 0 ≤ cost * f := by
  rcases le_total cost 0 with hc | hc
  · rw [min_eq_left hc, mul_comm g]
    exact mul_le_mul_of_nonpos_left cap hc
  · rw [min_eq_right hc, mul_zero]
    exact mul_nonneg hc pos

/-- The square-root modulus persists when negative discriminants are clipped. -/
theorem sqrt_difference (u v : ℝ) : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  wlog order : v ≤ u generalizing u v
  · rw [abs_sub_comm (Real.sqrt u), abs_sub_comm u]
    exact this v u (le_of_not_ge order)
  have roots := Real.sqrt_le_sqrt order
  rw [abs_of_nonneg (sub_nonneg.mpr roots), abs_of_nonneg (sub_nonneg.mpr order)]
  by_cases pos : 0 ≤ v
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [Real.sq_sqrt pos, Real.sq_sqrt (pos.trans order),
      mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr roots)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge pos), sub_zero]
    apply Real.sqrt_le_sqrt
    linarith

/-- A momentum- and depth-uniform error estimate for gridding the
propagated normal momentum even through its grazing threshold. -/
theorem section_mesh {a b d e R D : ℝ} (bound : |b| ≤ R)
    (hd : d ∈ Icc 0 D) (he : e ∈ Icc 0 D) :
    |Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) - Real.sqrt (a ^ 2 + 2 * e * b - e ^ 2)| ≤
      Real.sqrt ((2 * R + 2 * D) * |d - e|) := by
  apply (sqrt_difference _ _).trans (Real.sqrt_le_sqrt ?_)
  have fac : a ^ 2 + 2 * d * b - d ^ 2 - (a ^ 2 + 2 * e * b - e ^ 2) =
      (2 * b - d - e) * (d - e) := by ring
  rw [fac, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp bound).1, (abs_le.mp bound).2, hd.1, hd.2, he.1, he.2]

/-- Normal momentum of the two equally populated signs of the tangential
perpendicular momentum. Real.sqrt is zero on negative inputs. Multiplying
by the common wall normal speed gives their section stress. -/
def paired (a b d : ℝ) : ℝ :=
  (Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) + Real.sqrt (a ^ 2 - 2 * d * b - d ^ 2)) / 2

theorem paired_nonneg (a b d : ℝ) : 0 ≤ paired a b d := by unfold paired; positivity

theorem paired_safe {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (width : 2 * d * b - d ^ 2 ≤ 3 * a ^ 2) : paired a b d ≤ a := by
  unfold paired
  by_cases hm : 0 ≤ a ^ 2 - 2 * d * b - d ^ 2
  · have hp : 0 ≤ a ^ 2 + 2 * d * b - d ^ 2 := by nlinarith [mul_nonneg hd hb]
    have square :
        (Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) + Real.sqrt (a ^ 2 - 2 * d * b - d ^ 2)) ^ 2
        ≤ (2 * a) ^ 2 := by
      nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hm, sq_nonneg d,
        sq_nonneg (Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) - Real.sqrt (a ^ 2 - 2 * d * b - d ^ 2))]
    linarith only [(sq_le_sq₀ (by positivity) (by positivity)).mp square]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm), add_zero]
    have h := Real.sqrt_le_sqrt (show a ^ 2 + 2 * d * b - d ^ 2 ≤ (2 * a) ^ 2 by linarith)
    rw [Real.sqrt_sq (by positivity)] at h
    linarith

/-- A symmetric wedge with perpendicular tangent momentum at most the
normal magnitude is safe at every depth. -/
theorem wedge_safe {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (wedge : b ≤ a) :
    paired a b d ≤ a := by
  apply paired_safe ha hb hd
  nlinarith only [sq_nonneg (d - b), sq_nonneg a, pow_le_pow_left₀ hb wedge 2]

/-- This smoothable momentum box has a bounded interval of possibly
positive depths. All momenta in the box share the same enclosure. -/
theorem box_safe {a b d s : ℝ} (hs : 0 < s) (ha : 0.99 * s ≤ a) (hb : 0 ≤ b)
    (bmax : b ≤ 5.01 * s) (hd : 0 ≤ d) (outside : d ≤ 0.25 * s ∨ 11 * s ≤ d) :
    paired a b d ≤ a := by
  have ha' : 0 ≤ a := by linarith
  apply paired_safe ha' hb hd
  rcases outside with low | high
  · have prod := mul_le_mul low bmax hb (by positivity : 0 ≤ 0.25 * s)
    nlinarith only [prod, pow_le_pow_left₀ (by positivity : 0 ≤ 0.99 * s) ha 2,
      sq_nonneg d, sq_nonneg s]
  · have h : 0 ≤ d - 2 * b := by linarith
    nlinarith only [mul_nonneg hd h, sq_nonneg a]

/-- At the marked depth the section stress exceeds 2.5 times the wall
stress on the same box. -/
theorem box_peak {a b s : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (amax : a ≤ 1.01 * s) (bmin : 4.99 * s ≤ b) : 2.5 * a < paired a b (5 * s) := by
  have rad : (5 * a) ^ 2 < a ^ 2 + 2 * (5 * s) * b - (5 * s) ^ 2 := by
    nlinarith only [pow_le_pow_left₀ ha amax 2, mul_le_mul_of_nonneg_left bmin hs.le,
      sq_pos_of_pos hs]
  have root := Real.sqrt_lt_sqrt (sq_nonneg (5 * a)) rad
  rw [Real.sqrt_sq (by positivity)] at root
  unfold paired
  linarith only [root, Real.sqrt_nonneg (a ^ 2 - 2 * (5 * s) * b - (5 * s) ^ 2)]

/-- For scales 1 and 50 the two possible positivity intervals are disjoint. -/
theorem one_box_at_each_depth (d : ℝ) :
    (d ≤ 0.25 * 1 ∨ 11 * 1 ≤ d) ∨ (d ≤ 0.25 * 50 ∨ 11 * 50 ≤ d) := by
  by_cases h : d ≤ 0.25 * 50
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (by linarith))

/-- Equal weights at two depths give a separating functional on either
population whenever one of the two section stresses is large. -/
theorem two_depth_separator {wall first second : ℝ} (firstPos : 0 ≤ first)
    (secondPos : 0 ≤ second) (peak : 2.5 * wall < first ∨ 2.5 * wall < second) :
    0.5 * wall < (first - wall) + (second - wall) := by rcases peak with h | h <;> linarith

/-- SI operating margins for the cold radial balls and the independently
retuned high-energy wedges at the original pressure. -/
theorem launch_wedge_margin {Qcold Qshell : ℝ} (ball : Qcold ≤ 595.001)
    (shell : Qshell ≤ (3 / 2) * 299792458 * 1e-15 * 480652.9902) :
    Qcold + Qshell < 596 ∧
      99 < (480652.9902 : ℝ) / (2 * 1.505e22 * 1.602176634e-19) ∧
      (480652.9902 : ℝ) / (2 * 1.505e22 * 1.602176634e-19) < 100 := by
  constructor
  · linarith
  · norm_num

end PlasmaLean.Design.WallDepthDuality
