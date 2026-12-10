/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.OmnigeneityBranches
public import PlasmaLean.Theory.Kinetic.ApproximateInvariant
import Mathlib.Tactic

/-! # Finite-pulse action barriers through changes of magnetic well

A branch offset is chosen once for each well. At an actual transition only the
discrepancy between the change of action and the change of offsets is charged.
The entrance and absorbing face must use those same offsets. -/

public section
namespace PlasmaLean.Kinetic.ActionSwitchTransport

open Finset MeasureTheory
open OmnigeneityBranches

/-- The two bounce-averaged Hamilton equations cancel the geometric
contribution to the rate of change of the physical action. -/
theorem action_rate {m p a radial angular er ea : ℝ}
    (r : m * radial = a + er) (s : m * angular = -p + ea) :
    m * (p * radial + a * angular) = p * er + a * ea := by
  linear_combination p * r + a * s

/-- At a true additive juncture, the jump into the compound well from one
component equals the measured actions of its other components. -/
theorem compound_jump {P W L : Type*} [DecidableEq W] (D : MarkedActions P W L)
    {p : P} {m : CompoundWell W} (matchSum : MatchesCompound D p m)
    {a : L} (ha : a ∈ D.regular p m.whole) (b : W → L)
    (hb : ∀ w ∈ m.parts, b w ∈ D.regular p w) {w : W} (hw : w ∈ m.parts) :
    D.action p m.whole a - D.action p w (b w) =
      ∑ i ∈ m.parts.erase w, D.action p i (b i) := by
  rw [matchSum.2.2 a ha b hb, ← Finset.sum_erase_add _ _ hw, add_sub_cancel_right]

/-- A smooth segment followed by one well change. Either term can be zero. -/
theorem segment_and_switch {J J' : ℝ → ℝ} {T t speed after old new jump : ℝ}
    (smooth : ∀ s ∈ Set.Icc 0 T, HasDerivAt J (J' s) s)
    (rate : ∀ s ∈ Set.Icc 0 T, |J' s| ≤ speed) (time : t ∈ Set.Icc 0 T)
    (change : |(after - J t) - (new - old)| ≤ jump) :
    |(after - new) - (J 0 - old)| ≤ speed * t + jump := by
  have eq : (after - new) - (J 0 - old) = (J t - J 0) + ((after - J t) - (new - old)) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add (invariant_drift smooth rate time) change)

/-- Every finite prefix has its own action budget. A terminal partial segment
is handled as a segment with zero jump. -/
theorem path_budget {W : Type*} (action : ℕ → ℝ) (well : ℕ → W) (offset : W → ℝ)
    (cost : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, |(action (i + 1) - offset (well (i + 1))) -
      (action i - offset (well i))| ≤ cost i) :
    |(action n - offset (well n)) - (action 0 - offset (well 0))| ≤ ∑ i ∈ range n, cost i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    exact (abs_sub_le _ (action n - offset (well n)) _).trans
      ((add_le_add (step n (Nat.lt_succ_self _))
        (ih (fun i hi => step i (Nat.lt_succ_of_lt hi)))).trans_eq (add_comm _ _))

/-- With a strictly larger gap between corrected entrance and boundary
values, this finite itinerary cannot end at the absorbing surface. -/
theorem excludes_hit {W : Type*} (action : ℕ → ℝ) (well : ℕ → W) (offset : W → ℝ)
    (cost : ℕ → ℝ) (n : ℕ) (gap : ℝ)
    (step : ∀ i < n, |(action (i + 1) - offset (well (i + 1))) -
      (action i - offset (well i))| ≤ cost i)
    (budget : ∑ i ∈ range n, cost i < gap) :
    ¬ gap ≤ |(action n - offset (well n)) - (action 0 - offset (well 0))| :=
  not_le_of_gt ((path_budget action well offset cost n step).trans_lt budget)

/-- The sum of measured increments on a closed itinerary is invariant under
any assignment of offsets. It gives a lower bound on total discrepancy. -/
theorem cycle_floor {W : Type*} (well : ℕ → W) (offset : W → ℝ)
    (jump : ℕ → ℝ) (n : ℕ) (closed : well n = well 0) :
    |∑ i ∈ range n, jump i| ≤
      ∑ i ∈ range n, |jump i - (offset (well (i + 1)) - offset (well i))| := by
  let acc (j : ℕ) := ∑ i ∈ range j, jump i
  have estimate := path_budget acc well offset
    (fun i => |jump i - (offset (well (i + 1)) - offset (well i))|) n (by
      intro i hi
      apply le_of_eq
      congr 1
      simp only [acc, sum_range_succ]
      ring)
  simpa [acc, closed] using estimate

/-- Construct offsets from the infima of path costs of a transition graph.
Extending a path in both directions along a junction supplies both signed
bounds. In a finite graph, absence of negative cycles gives the lower bounds. -/
theorem shortest_path_offsets {W : Type*} (costs : W → Set ℝ) {u v : W} {jump tol : ℝ}
    (nonempty : ∀ w, (costs w).Nonempty) (bounded : ∀ w, BddBelow (costs w))
    (fwd : ∀ x ∈ costs u, x + (jump + tol) ∈ costs v)
    (rev : ∀ x ∈ costs v, x + (-jump + tol) ∈ costs u) :
    |jump - (sInf (costs v) - sInf (costs u))| ≤ tol := by
  have extend {i j : W} {price : ℝ} (h : ∀ x ∈ costs i, x + price ∈ costs j) :
      sInf (costs j) - price ≤ sInf (costs i) := by
    apply le_csInf (nonempty i)
    intro x hx
    linarith only [csInf_le (bounded j) (h x hx)]
  exact abs_le.mpr ⟨by linarith only [extend fwd], by linarith only [extend rev]⟩

/-- Two junctions connect the same labeled pair. No constant offset difference
can fit both to smaller than half the difference of their measured jumps. -/
theorem two_junction_floor (a b d : ℝ) :
    |a - b| / 2 ≤ max |a - d| |b - d| := by
  have h := abs_sub_le a d b
  rw [abs_sub_comm d b] at h
  linarith only [h, le_max_left |a - d| |b - d|, le_max_right |a - d| |b - d|]

/-- The minimax cost for the two junctions is attained by one midpoint. -/
theorem midpoint_attains (a b : ℝ) :
    max |a - (a + b) / 2| |b - (a + b) / 2| = |a - b| / 2 := by
  have h : a - (a + b) / 2 = (a - b) / 2 := by ring
  have k : b - (a + b) / 2 = -((a - b) / 2) := by ring
  rw [h, k, abs_neg, max_self, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- A nonconstant action on each radius can still have small radial orbits.
The inequality holds for arbitrary changes of field-line angle and arbitrary
mode number. The action variation during the pulse is explicitly charged. -/
theorem corrugated_excursion {k amplitude x y u v drift : ℝ}
    (hk : 0 < k) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (budget : |(k * y + amplitude * v) - (k * x + amplitude * u)| ≤ drift) :
    |y - x| ≤ (2 * |amplitude| + drift) / k := by
  have id : (y - x) * k =
      (k * y + amplitude * v - (k * x + amplitude * u)) + amplitude * (u - v) := by ring
  have uv := abs_sub_le u 0 v
  simp only [sub_zero, zero_sub, abs_neg] at uv
  apply (le_div_iff₀ hk).mpr
  rw [← abs_of_pos hk, ← abs_mul, id]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [budget, mul_le_mul_of_nonneg_left
    (uv.trans ((add_le_add hu hv).trans_eq (by norm_num : (1 : ℝ) + 1 = 2))) (abs_nonneg amplitude)]

/-- For any number- or energy-weighted birth measure, actual first hits are
charged to the uncovered cohort and the cohort with exhausted action margin. -/
theorem weighted_hit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hit covered : Set Ω) (margin spent : Ω → ℝ)
    (crossing : ∀ w ∈ hit, w ∈ covered → margin w ≤ spent w) :
    μ hit ≤ μ coveredᶜ + μ {w ∈ covered | margin w ≤ spent w} := by
  apply (measure_mono (t := coveredᶜ ∪ {w ∈ covered | margin w ≤ spent w}) ?_).trans
    (measure_union_le _ _)
  intro w hw
  by_cases h : w ∈ covered
  · exact Or.inr ⟨h, crossing w hw h⟩
  · exact Or.inl h

end PlasmaLean.Kinetic.ActionSwitchTransport
