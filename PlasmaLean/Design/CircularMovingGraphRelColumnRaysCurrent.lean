/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRaysModes

/-! # Current controlled by homogeneous phase deviation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Kernel.Local.Reaction Planar
open Average (Spacetime)


theorem flowAt_le (e : ℝ) (u v : Cell) (i : Fin 3) :
    ‖Kinetic.flowAt e u i - Kinetic.flowAt e v i‖ ≤ ‖charges e‖ * ‖u - v‖ := by
  let f := fun y : Species.Momentum => Kinetic.velocity y i * Kinetic.chargeTest e y
  have c : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro j
    exact (((PiLp.continuous_apply 2 _ i).comp
      (Average.V_smooth (masses_pos j)).continuous)).mul continuous_const
  have b (y) : ‖f y‖ ≤ ‖charges e‖ := by
    unfold f
    rw [norm_mul]
    have k := (PiLp.norm_apply_le (Kinetic.velocity y) i).trans
      (Average.V_bound (masses_pos _) _)
    exact (mul_le_of_le_one_left (norm_nonneg _) k).trans (norm_le_pi_norm (charges e) y.1)
  rw [← Kinetic.current_coord,← Kinetic.current_coord]
  exact (integralTest_lip c.measurable (norm_nonneg _) b).norm_sub_le u v

variable {T e L C : ℝ} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {U : ℝ → Cell} {ψ : ℝ × Space → ℝ}
    {r : ℝ × Space → Cell} {Y : Screen}

def deviationMass (ψ : ℝ × Space → ℝ) (r : ℝ × Space → Cell) (U : ℝ → Cell)
    (x : ℝ × Space) := ‖r x - U x.1‖ * ψ x

theorem RayWeight.current (w : RayWeight T ψ) (p : 0 ≤ T) (b : Kinetic.PhaseBox C g)
    (id : ∀ᵐ x ∂Planar.slab T, Y x = fieldPair (Kinetic.current e L g) x)
    (zero : ∀ᵐ x ∂strip T, Kinetic.flowAt e (U x.1) = 0)
    (agree : ∀ᵐ x ∂strip T, ψ x ≠ 0 → cellsOf L g (projectLine x) = r x)
    (i : Integrable (deviationMass ψ r U) (strip T)) :
    Weighs T (fun x => ‖Y (projectLine x)‖ * ψ x)
      (10*(T*(‖charges e‖ * ∫ x, deviationMass ψ r U x ∂strip T))) := by
  refine w.field p (b.bounded e L) ?_ id
  intro l
  rw [← integral_const_mul]
  refine integral_mono_ae (w.source (b.bounded e L l)) (i.const_mul _) ?_
  filter_upwards [zero,agree] with x hx j
  change ‖Kinetic.flowAt e (cellsOf L g (projectLine x)) l‖ * ψ x ≤
    ‖charges e‖ * (‖r x - U x.1‖ * ψ x)
  by_cases y : ψ x = 0
  · simp [y]
  rw [j y,← mul_assoc]
  have q := flowAt_le e (r x) (U x.1) l
  rw [hx,PiLp.zero_apply,sub_zero] at q
  exact mul_le_mul_of_nonneg_right q (w.pos _)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
