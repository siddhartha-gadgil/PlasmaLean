/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedTolerance
public import PlasmaLean.Design.CircularMovingGraphRelLayerPressure

/-! # Spherical probability packets with nontrivial radial moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {μ : Measure Space} {m l : ℝ}

/-- A species before angular modulation and before the momentum is rescaled.
The occupation weights are supplied separately. -/
structure Seed where
  mass : ℝ
  mass_pos : 0 < mass
  law : Measure Space
  prob : IsProbabilityMeasure law
  spherical : Kernel.Spherical law
  packet : Packet law

namespace Seed

variable (a : Seed)

theorem norm : a.law.real univ = 1 := by
  let := a.prob
  exact probReal_univ

theorem lives : ∀ᵐ u ∂a.law, u ∈ tsupport a.packet.f := by
  let := a.prob
  let U := (tsupport a.packet.f)ᶜ
  have m : MeasurableSet U := (isClosed_tsupport _).measurableSet.compl
  have z : (fun x => a.packet.f x * U.indicator (fun _ => (1:ℝ)) x) = fun _ => 0 := by
    ext x
    by_cases h : x ∈ U
    · rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
    rw [indicator_of_notMem h,mul_zero]
  have e := a.packet.eval (U.indicator (fun _ => (1:ℝ))) (measurable_const.indicator m)
  rw [integral_indicator_const _ m,z,integral_zero,smul_eq_mul,mul_one] at e
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp e.symm)

theorem radial : Radial a.law (fun _ => 1) := by
  obtain ⟨r,b⟩ := (isBounded_iff_subset_closedBall 0).mp a.packet.k.isBounded
  exact ⟨a.spherical,⟨r,a.lives.mono fun _ h => b h⟩,continuous_const,fun _ _ => rfl⟩

theorem off_origin : ∃ u : Space, u ≠ 0 ∧ a.packet.f u ≠ 0 := by
  by_contra! h
  have n : ∀ᵐ u : Space, u ≠ 0 := ae_iff.mpr (by simp)
  have z : a.packet.f =ᵐ[volume] (fun _ => 0) := n.mono h
  have e := a.packet.mass
  rw [integral_congr_ae z,integral_zero,a.norm] at e
  exact zero_ne_one e

theorem positive {f : Space → ℝ} (c : Continuous f) (z : 0 ≤ f)
    (p : ∀ x, x ≠ 0 → 0 < f x) : 0 < ∫ x, f x ∂a.law := by
  obtain ⟨u,h,b⟩ := a.off_origin
  rw [← a.packet.eval f c.measurable]
  have k := a.packet.c.mul c
  exact integral_pos_of_integrable_nonneg_ne_zero k
    (k.integrable_of_hasCompactSupport a.packet.k.mul_right)
    (fun x => mul_nonneg (a.packet.p _) (z x)) (mul_ne_zero b (p _ h).ne')

end Seed

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
