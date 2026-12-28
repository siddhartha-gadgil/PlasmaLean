/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetDecay

/-! # Causal startup from an empty radiation field with temporary heating -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

/-- Replace precisely the heat that the missing initial photons
would have supplied. The beam that is evolved has launch value zero. -/
def boost (b t : ℝ) (z : Space) := m.loss 0 t z - m.loss b t z

theorem continuous_loss (b : ℝ) : Continuous (Function.uncurry (m.loss b)) :=
  m.cj.sub (m.ca.mul (m.continuous_mean b))

theorem continuous_boost (b : ℝ) : Continuous (Function.uncurry (m.boost b)) :=
  (m.continuous_loss 0).sub (m.continuous_loss b)

theorem boost_eq (b t : ℝ) (z : Space) :
    m.boost b t z = m.rate t z * (m.mean b t z - m.mean 0 t z) := by
  unfold boost loss
  ring

end Medium

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L t d A : ℝ} (r : Regime m S R L)
include r

theorem boost_launch (z : Space) : m.boost (S 0) 0 z = m.emission 0 z := by
  rw [Medium.boost_eq,Medium.initial_mean,Medium.initial_mean,sub_zero,
    r.balance 0 (by norm_num)]

theorem empty_nonneg (ht : t ∈ Icc (0:ℝ) 10) (z v : Space) :
    0 ≤ m.intensity 0 t z v := by
  unfold Medium.intensity Medium.beam along
  rw [zero_add]
  refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht.1 ?_)
  intro s hs
  have h : s ∈ Icc (0:ℝ) 10 := ⟨hs.1,hs.2.trans ht.2⟩
  dsimp only
  rw [r.balance s h]
  exact mul_nonneg (Real.exp_pos _).le (mul_pos (r.positive s h _) (r.range s h).1).le

theorem boost_bounds (ht : t ∈ Icc (0:ℝ) 10)
    (floor : ∀ s ∈ Icc (0:ℝ) 10, ∀ z, d ≤ m.rate s z)
    (cap : ∀ z, m.rate t z ≤ A) (z : Space) :
    m.boost (S 0) t z ∈ Icc 0 (A*L*Real.exp (-(d*t))) := by
  obtain ⟨a,b⟩ := m.mean_gap ht (r.range 0 (by norm_num)).1.le floor z
  rw [Medium.boost_eq,mul_assoc]
  have p := (r.positive t ht z).le
  exact ⟨mul_nonneg p a,mul_le_mul (cap z)
    (b.trans (mul_le_mul_of_nonneg_right (r.range 0 (by norm_num)).2 (Real.exp_pos _).le))
    a (p.trans (cap z))⟩

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
