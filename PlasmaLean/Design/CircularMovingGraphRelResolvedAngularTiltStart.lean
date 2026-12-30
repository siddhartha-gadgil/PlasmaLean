/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltInitial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltInput

/-! # Initial meridian energy is subexponential in degree -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

theorem sq_scaled {x M : ℝ} {n : ℕ} (p : 0 ≤ r) (h : r^n * |x| ≤ M) :
    r^(2*n) * x^2 ≤ M^2 := by
  have a := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs,←pow_mul,mul_comm n] at a
  exact a

theorem Chain.initial_energy (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1)
    (j k : ℕ) : ∃ C ≥ (0:ℝ), ∀ n, r^(2*n) * slice (density k (jet y j k n)) 0 ≤ C := by
  obtain ⟨M,p₁,h⟩ := c.initial_bound p j k
  obtain ⟨N,p₂,g⟩ := c.initial_bound p j (k+1)
  have pr := p.1
  have pg : 0 ≤ gap k := by linarith [gap_ge k]
  let D := N^2 + gap k*M^2
  refine ⟨2*D,by unfold D; positivity,?_⟩
  intro n
  rw [← slice_mul]
  have a := (at_time ((c.regular j k n).density_cont k) 0).const_mul (r^(2*n))
  calc
    _ ≤ ∫ _ : ℝ in (-1:ℝ)..1, D := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (a.intervalIntegrable _ _) intervalIntegrable_const
      intro z hz
      have b := sq_scaled pr.le (h n z hz)
      have d := sq_scaled pr.le (g n z hz)
      dsimp only at d b
      rw [jet_space] at d
      simp only [density,mul_zero,Real.exp_zero,one_mul,D]
      rw [mul_add,mul_left_comm (r ^ _),mul_left_comm (r ^ _) (gap k * weight k z)]
      refine add_le_add ((mul_le_of_le_one_left (by positivity) (weight_le (k+1) hz)).trans d) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (by positivity) (weight_le k hz)).trans b) pg
    _ = 2*D := by norm_num [intervalIntegral.integral_const]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
