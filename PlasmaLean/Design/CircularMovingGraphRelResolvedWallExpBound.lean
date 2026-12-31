/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpPrice

/-! # A multiplicative comparison for the corrected exponential test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {d l : ℝ} {S : Set Space}


def baseExp (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (l α P : ℝ) :=
  corrected y i (rising l χ) α (gain α) P

theorem base_compare (y : SI.System W)
    (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hp : 0 < P)
    (hd : 0 < d) (hm : 0 ≤ M) (hl : 0 ≤ l) (t : expPrice i P d M l ≤ α)
    (z : Kinetic.State) :
    rising l χ z.2.1 / 2 ≤ (baseExp y i χ l α P).1 z ∧
      (baseExp y i χ l α P).1 z ≤ 3 * rising l χ z.2.1 / 2 := by
  obtain ⟨a, e, _⟩ := expPrice_bounds hp hd hm hl t
  have v := rising_pos l χ z.2.1
  have r := gain_pos a
  have h := rising_grad s g hl z.2.1
  have j : |(baseExp y i χ l α P).1 z - rising l χ z.2.1| ≤
      1 / 2 * rising l χ z.2.1 := by
    refine (value_bound y i _ r a hp z).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e v.le))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (by positivity)) r.le).trans_eq ?_
    unfold endpoint
    ring
  obtain ⟨m, n⟩ := abs_le.mp j
  constructor <;> linarith only [m,n]

theorem base_drift (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hp : 0 < P)
    (hd : 0 < d) (hm : 0 ≤ M) (hl : 1 ≤ l) (t : expPrice i P d M l ≤ α)
    (a : Rate y i α) (z : Kinetic.State) (p : ‖z.2.2‖ ≤ P) (m : ‖lorentz y i z‖ ≤ M) :
    (baseExp y i χ l α P).2.1 z ≤ 1 / 80 * (l * rising l χ z.2.1) := by
  have u := zero_le_one.trans hl
  obtain ⟨ha, _, e⟩ := expPrice_bounds hp hd hm u t
  have r := gain_pos ha
  have v := rising_pos l χ z.2.1
  unfold baseExp
  by_cases k : z.2.2 = 0
  · rw [at_zero _ _ _ _ _ _ z k]
    positivity
  refine (le_abs_self _).trans ((drift_bound y i (rising_smooth s l) ha r hp z p
    (a _ k)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e (mul_nonneg u v.le))))
  have j := rising_grad s g u z.2.1
  have h := rising_second s g hl z.2.1
  have c := light_pos
  have b := SI.rest_pos i
  have x := first_nonneg hd
  have w := second_nonneg d
  let V := rising l χ z.2.1
  let G := l * V * (firstPrice / d)
  let H₂ := l * V * (secondPrice / d ^ 2 + l * (firstPrice / d) ^ 2)
  have hg : 0 ≤ G := (norm_nonneg _).trans j
  have hh : 0 ≤ H₂ := (norm_nonneg _).trans h
  calc
    _ ≤ gain α * (SI.light / SI.rest i) * G +
        gain α * (P ^ 3 * SI.light * H₂ + 5 * P ^ 2 * G * M) := by
      change ‖fderiv ℝ (rising l χ) z.2.1‖ ≤ G at j
      change ‖fderiv ℝ (fderiv ℝ (rising l χ)) z.2.1‖ ≤ H₂ at h
      gcongr
    _ = _ := by unfold G H₂ V growth varianceCost remainder streaming forcing; ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
