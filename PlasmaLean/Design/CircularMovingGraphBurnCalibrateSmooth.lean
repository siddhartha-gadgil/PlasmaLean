/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateLaunch
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Concrete smooth incident energy cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

open scoped ContDiff

def window (E : ℝ) := smoothTransition (200-E)

theorem window_smooth : ContDiff ℝ ∞ window :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem window_decreases : Antitone window :=
  fun _ _ h => smoothTransition.monotone (sub_le_sub_left h _)

theorem window_filter : FilterLaw window where
  cont := window_smooth.continuous
  range _ := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  full _ h := smoothTransition.one_of_one_le (by linarith)

theorem window_off (E : ℝ) (h : 200 ≤ E) : window E = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem window_launch : ∃ T : ℝ, ∃ ht : T ∈ Icc 15 15.01,
    PlasmaLean.Circular.Construction.Flow.Persist.Burn.Launch
      (window_filter.cut ht).law (capped T) :=
  window_filter.calibrated window_off

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
