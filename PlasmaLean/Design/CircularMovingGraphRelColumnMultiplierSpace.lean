/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierInt

/-! # Integrating the estimate on pairs at a fixed time -/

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

theorem space_bound {f w a m g q s j : Y × Y → ℝ} {H y h N O B Λ : ℝ}
    (fi : Integrable f) (wi : Integrable w) (ai : Integrable a) (mi : Integrable m)
    (gi : Integrable g) (qi : Integrable q) (si : Integrable s) (ji : Integrable j)
    (p : 0 ≤ y) (v : h ∈ Icc (0:ℝ) 1) (n : 0 ≤ N)
    (b : 0 ≤ B) (l : 0 ≤ Λ) (u : (∫ x, m x) ≤ O)
    (r : (∫ x, g x) ≤ B * (Λ + ∫ x, a x))
    (z : ∀ᵐ x, f x + H * w x + y * (3/4) * a x ≤
      y * m x + h * (N * g x + 2 * q x) + N * s x + (2 + 2 * |H|) * j x) :
    (∫ x, f x) + H * (∫ x, w x) + (3/4) * (y * ∫ x, a x) ≤
      y * O + N*B*Λ + N*B*(h * ∫ x, a x) + 2*(h * ∫ x, q x) +
        N * (∫ x, s x) + (2 + 2 * |H|) * (∫ x, j x) := by
  have x := fi.add (wi.const_mul H)
  have k := (gi.const_mul N).add (qi.const_mul 2)
  have e := (mi.const_mul y).add (k.const_mul h)
  have o := e.add (si.const_mul N)
  have i := integral_mono_ae (x.add (ai.const_mul (y*(3/4))))
    (o.add (ji.const_mul (2 + 2 * |H|))) z
  erw [integral_add x (ai.const_mul (y*(3/4))),integral_add fi (wi.const_mul _),
    integral_add o (ji.const_mul (2+2 * |H|)),integral_add e (si.const_mul _),
    integral_add (mi.const_mul _) (k.const_mul _),
    integral_const_mul h,integral_add (gi.const_mul _) (qi.const_mul _)] at i
  simp only [integral_const_mul] at i
  have t := mul_le_of_le_one_left (show 0 ≤ N*B*Λ by positivity) v.2
  linear_combination i + mul_le_mul_of_nonneg_left u p +
    mul_le_mul_of_nonneg_left r (mul_nonneg v.1 n) + t

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
