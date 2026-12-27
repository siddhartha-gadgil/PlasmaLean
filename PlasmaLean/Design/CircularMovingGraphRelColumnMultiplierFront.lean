/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierPrice
public import PlasmaLean.Design.CircularMovingGraphRelColumnCombineSlot

/-! # Using the actual moving-front estimate at all admitted scales -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

theorem front_bounds {T R : ℝ} {U : ℝ → Y → ℝ}
    (f : FrontPair.Uniform T (fun η ρ => FrontPair.joint R η ρ U)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {η ε v}, 0 < η → η ≤ ε → ε ≤ 1 → η ≤ c*ε →
      Variation.Weight ε v →
      JointInt T (singularPart R η v U) ∧
        total T (singularPart R η v U) ≤ C*(1+log (1/ε)) := by
  obtain ⟨c,C,p,g,j,k⟩ := f
  refine ⟨c,C,p,g,?_⟩
  intro η ε v h l b m w
  have e := h.trans_le l
  have d : FrontPair.Bound T (C*(1+log (1/ε))) (Function.uncurry (singularPart R η v U)) := by
    rcases w with rfl | rfl
    · exact k ε e b η h m
    have r := j η h (m.trans (mul_le_of_le_one_right p.le b))
    exact ⟨r.1,r.2.trans (le_mul_of_one_le_right g (le_add_of_nonneg_right
      (log_nonneg ((one_le_div e).mpr b))))⟩
  have i : JointInt T (singularPart R η v U) := d.1
  unfold JointInt at i
  exact ⟨i,(integral_prod _ i).symm.le.trans d.2⟩

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
