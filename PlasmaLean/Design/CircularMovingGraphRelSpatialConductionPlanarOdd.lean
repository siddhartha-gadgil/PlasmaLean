/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarFan

/-! # Odd moments against departures from a half-turn invariant density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {f F G : Space → ℝ} {A : ℝ}

def skew (F : Space → ℝ) := ∫ p, |F (halfTurn p) - F p|

theorem odd_test (j : Integrable F) (c : Continuous f) (bound : ∀ p, ‖f p‖ ≤ A)
    (odd : ∀ p, f (halfTurn p) = -f p) :
    2 * |∫ p, F p * f p| ≤ skew F * A := by
  let G := F ∘ halfTurn
  have k : Integrable G := halfTurn.measurePreserving.integrable_comp_of_integrable j
  have m := ae_of_all volume bound
  have v : (∫ p, F p * f p) = -(∫ p, G p * f p) := by
    rw [← integral_neg]
    refine Eq.trans (halfTurn.measurePreserving.integral_comp
      halfTurn.toHomeomorph.measurableEmbedding (fun p => F p * f p)).symm ?_
    simp [odd,G]
  have eq : (∫ p, (F p-G p) * f p) = 2 * (∫ p, F p * f p) := by
    simp only [sub_mul]
    rw [integral_sub (j.mul_bdd c.aestronglyMeasurable m) (k.mul_bdd c.aestronglyMeasurable m)]
    linarith
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,← eq,← Real.norm_eq_abs,
    skew,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((k.sub j).abs.mul_const _)
  filter_upwards with p
  rw [norm_mul,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)

theorem skew_le (j : Integrable F) (k : Integrable G)
    (even : ∀ p, G (halfTurn p) = G p) :
    skew F ≤ 2 * ∫ p, |F p-G p| := by
  let U (p : Space) := |F p-G p|
  have b : Integrable U := (j.sub k).abs
  have a := halfTurn.measurePreserving.integrable_comp_of_integrable b
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (a.add b) ?_).trans
  · rw [integral_add' a b,two_mul]
    exact (congrArg (· + ∫ p, U p) (halfTurn.measurePreserving.integral_comp
      halfTurn.toHomeomorph.measurableEmbedding U)).le
  filter_upwards with p
  simp only [Pi.add_apply,Function.comp_apply,U,even]
  rw [abs_sub_comm (F p)]
  exact abs_sub_le _ _ _

variable {g : Densities}

theorem density_int (a : PhaseBox C g) (i : Fin 6) (L : ℝ) (z : ℝ × ℝ) :
    Integrable (Change.density L g i z) :=
  (Comparison.slot_int (cellsOf L g z) i).congr (Change.density_slot a i L z)

theorem skew_phase (a : Launch l L) (b : Launch r₀ L) (v : PhaseBox C g)
    (i : Fin 6) (z : ℝ × ℝ) :
    skew (Change.density L g i z) ≤ 2 * distance g (ballistic l r₀) L i z := by
  obtain ⟨A,w⟩ := ballistic_box l r₀
  have ev : ∀ p, Change.density L (ballistic l r₀) i z (halfTurn p) =
      Change.density L (ballistic l r₀) i z p := by
    intro p
    simp [Change.density,indicator,turn_ballistic a b]
  refine (skew_le (density_int v i L z) (density_int w i L z) ev).trans ?_
  rw [distance,← integral_indicator measurableSet_closedBall]
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ closedBall (0:Space) L <;> simp [Change.density,indicator,h]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
