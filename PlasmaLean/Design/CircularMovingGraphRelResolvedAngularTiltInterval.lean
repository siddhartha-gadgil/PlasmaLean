/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltWeights

/-! # Weighted bounds on arbitrary subintervals -/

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

theorem bound_interval {a b : ℝ} {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) (n : ∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ g z)
    (ia : a ∈ Icc (-1:ℝ) 1) (ib : b ∈ Icc (-1:ℝ) 1)
    (h : ∀ z ∈ uIcc a b, |f z| ≤ g z) :
    |∫ z in a..b, f z| ≤ ∫ z in (-1:ℝ)..1, g z := by
  have eq : |∫ z in a..b, f z| = |∫ z in min a b..max a b, f z| := by
    rcases le_total a b with l | l
    · rw [min_eq_left l,max_eq_right l]
    rw [min_eq_right l,max_eq_left l,intervalIntegral.integral_symm b a,abs_neg]
  have d : min a b ≤ max a b := min_le_max
  rw [eq]
  apply (intervalIntegral.abs_integral_le_integral_abs d).trans
  apply (intervalIntegral.integral_mono_on d (cf.abs.intervalIntegrable _ _)
    (cg.intervalIntegrable _ _) h).trans
  refine intervalIntegral.integral_mono_interval (le_min ia.1 ib.1) d
    (max_le ia.2 ib.2) ?_ (cg.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact n z (Ioc_subset_Icc_self hz)

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

theorem Chain.controlled_integral (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k : ℕ)
    (q : ℕ) (hq : k+1 ≤ 2*q) {D : ℝ} (pd : 0 ≤ D) :
    ∃ C ≥ (0:ℝ), ∀ n t, 0 ≤ t →
      ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, ∀ f : ℝ → ℝ, Continuous f →
      (∀ z ∈ uIcc a b, |f z| ≤ D*(1-z^2)^q) →
      |∫ z in a..b, f z * rescaled y r j k n t z| ≤ C := by
  obtain ⟨C,u,h⟩ := c.weighted p j k q hq
  refine ⟨D*C,by positivity,?_⟩
  intro n t ht a ia b ib f cf hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h n t ht) pd)
  rw [← intervalIntegral.integral_const_mul]
  have g := c.rescaled_cont r j k n t
  apply bound_interval (cf.mul g) (by fun_prop) _ ia ib
  · intro z hz
    rw [Pi.mul_apply,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf z hz) (abs_nonneg _)
  intro z hz
  have h : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  positivity

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
