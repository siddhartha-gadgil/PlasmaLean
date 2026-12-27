/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierBall
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripInterfaces
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationSlot

/-! # A single flat or weighted majorant for both moving fronts -/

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

def ordinary (R η : ℝ) (v : ℝ → ℝ) (U : ℝ → Y → ℝ) (t : ℝ) (x : Y × Y) :=
  if ‖x.1.2‖ < R then Variation.base v x.1 * FrontPair.cost η U (t,x) *
    FrontPair.J η (x.2-x.1) else 0

def singularPart (R η : ℝ) (v : ℝ → ℝ) (U : ℝ → Y → ℝ) (t : ℝ) (x : Y × Y) :=
  FrontPair.joint R η (fun p => v ‖p‖) U (t,x)

variable {R η ε : ℝ} {v : ℝ → ℝ} {U : ℝ → Y → ℝ}

theorem ordinary_pos (h : Variation.Weight ε v) (R η : ℝ) (U : ℝ → Y → ℝ)
    (t : ℝ) (x : Y × Y) :
    0 ≤ ordinary R η v U t x := by
  have b := h.base_nonneg x.1
  have j := FrontPair.J_pos η (x.2-x.1)
  unfold ordinary FrontPair.cost
  split <;> positivity

theorem singular_eq (R η : ℝ) (v : ℝ → ℝ) (U : ℝ → Y → ℝ) (t : ℝ) (x : Y × Y) :
    singularPart R η v U t x = ordinary R η v U t x * (strip η (t,x.1.1) / η) := by
  simp only [singularPart,ordinary,FrontPair.joint,FrontPair.left,FrontPair.base,FrontPair.kernel,
    Variation.base]
  split <;> ring

theorem singular_pos (h : Variation.Weight ε v) (R : ℝ) (p : 0 < η) (U : ℝ → Y → ℝ)
    (t : ℝ) (x : Y × Y) :
    0 ≤ singularPart R η v U t x := by
  rw [singular_eq]
  exact mul_nonneg (ordinary_pos h _ _ _ _ _) (div_nonneg (strip_nonneg ..) p.le)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
