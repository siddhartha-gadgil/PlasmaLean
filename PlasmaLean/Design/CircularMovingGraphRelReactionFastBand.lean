/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionFastWindow

/-! # Fast-helium energy and pressure on the actual transfer window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

open Fields Real MeasureTheory Set Filter Topology Metric Mild Flight.Species
open Kernel.Local.Reaction (Parameters species_ae events lossU birthU birthK)
open scoped ENNReal NNReal

namespace Window

variable (w : Window)

/-- Only the support restriction of N-465 is needed here.
The full-transfer plateau is a separate property of the physical window. -/
def AlphaBand : Prop :=
  ∀ x, w.χ x ≠ 0 → shellK Collision.A x ∈ Icc (1000:ℝ) 7000

/-- Fast helium kinetic inventory sampled by the same transfer multiplier
as the number sink. -/
def fastK := w.weighted 4 (shellK Collision.A)

/-- Fast helium pressure inventory sampled by that multiplier. -/
def fastU := w.weighted 4 (Kernel.pressureTest Collision.A)

/-- The U/K deficit on the transfer window is below one part in a thousand. -/
theorem fast_pressure {k : ℝ} (h : k ∈ Icc (1000:ℝ) 7000) :
    pressureAt Collision.A k ∈ Icc (0.999*k) k := by
  have a := Collision.positive.2.2.1
  have p : 0 < k := lt_of_lt_of_le (by norm_num) h.1
  have d := (deficits a p.le).1
  have b : k^2 / (2*(Collision.A+k)) ≤ 0.001*k := by
    rw [div_le_iff₀ (by positivity)]
    have e : k ≤ 0.001 * (2*(Collision.A+k)) := by
      linarith only [h.2,Collision.masses.2.2.2.1.1]
    linarith only [mul_le_mul_of_nonneg_left e p.le]
  exact ⟨by linarith only [d,b],(pressure_deficit a p).2.le⟩

variable {w} (h : w.AlphaBand)

include h

/-- Size of the kinetic test on the effective support. -/
theorem AlphaBand.kinetic (x : Space) (e : w.χ x ≠ 0) :
    ‖shellK Collision.A x‖ ≤ 7000 :=
  (Real.norm_of_nonneg (shellK_nonneg _ _)).le.trans (h x e).2

/-- Size of the pressure test on the effective support. -/
theorem AlphaBand.pressure (x : Space) (e : w.χ x ≠ 0) :
    ‖Kernel.pressureTest Collision.A x‖ ≤ 7000 := by
  obtain ⟨a,b⟩ := fast_pressure (h x e)
  have y : 0 ≤ Kernel.pressureTest Collision.A x :=
    (mul_nonneg (by norm_num) (shellK_nonneg _ _)).trans a
  exact (Real.norm_of_nonneg y).le.trans (b.trans (h x e).2)

/-- Regularity of the unscaled sample used in heat deposition. -/
theorem AlphaBand.fastK_reg : Reg (fun _ => w.fastK) :=
  w.weighted_reg (Kernel.kinetic_meas _) h.kinetic (by norm_num) 4

/-- Regularity of the unscaled sample used in the pressure controller. -/
theorem AlphaBand.fastU_reg : Reg (fun _ => w.fastU) :=
  w.weighted_reg (Kernel.pressure_meas _) h.pressure (by norm_num) 4

/-- Physical inequalities between the three moments, independent of the
clipping threshold and the outer electron cutoff. -/
theorem AlphaBand.moments (u : Cell) :
    w.fastK u ∈ Icc (1000 * w.number 4 u) (7000 * w.number 4 u) ∧
    w.fastU u ∈ Icc (0.999 * w.fastK u) (w.fastK u) := by
  have a : Integrable (fun x => w.χ x * clip w.M u (4,x)) := by
    simpa only [mul_one] using w.weighted_int (φ := fun _ => 1)
      measurable_const (B := 1) (fun _ _ => by simp) zero_le_one 4 u
  have k := w.weighted_int (Kernel.kinetic_meas _) h.kinetic (by norm_num) 4 u
  have b := w.weighted_int (Kernel.pressure_meas _) h.pressure (by norm_num) 4 u
  have pos := species_ae (clip_box w.mp u) 4
  unfold fastK fastU weighted number
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine ⟨⟨integral_mono_ae (a.const_mul _) k ?_,integral_mono_ae k (a.const_mul _) ?_⟩,
    integral_mono_ae (k.const_mul _) b ?_,integral_mono_ae b k ?_⟩
  all_goals
    filter_upwards [pos] with x z
    by_cases e : w.χ x = 0
    · simp [e]
    have d := mul_nonneg (w.input x).1 z.1
  · rw [mul_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_left (h x e).1 d
  · rw [mul_comm (7000:ℝ)]
    exact mul_le_mul_of_nonneg_left (h x e).2 d
  · rw [mul_left_comm (0.999:ℝ)]
    exact mul_le_mul_of_nonneg_left (fast_pressure (h x e)).1 d
  · exact mul_le_mul_of_nonneg_left (fast_pressure (h x e)).2 d

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
