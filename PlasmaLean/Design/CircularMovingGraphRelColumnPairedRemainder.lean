/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedAxis

/-! # Uniform remainder for inverse cube rates -/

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

namespace Absorption

variable {r ν α L B P E : ℝ}

def base (α L B P : ℝ) := B^2 / α + (14*L)^2*α + L*B + L*P^2

def error (α L P : ℝ) := P^4 / α + L*P^2

theorem base_nonneg (a : 0 < α) (l : 0 ≤ L) (b : 0 ≤ B) (P : ℝ) :
    0 ≤ base α L B P := by
  unfold base
  positivity

theorem error_nonneg (a : 0 < α) (l : 0 ≤ L) (P : ℝ) :
    0 ≤ error α L P := by
  unfold error
  positivity

theorem cube_remainder (h : 0 < r) (a : 0 < α) (v : ν = α/r^3)
    (l : 0 ≤ L) (e : |E| ≤ B) (k : r ≤ P) (Y Z : ℝ) :
    remainder r ν L E Y Z ≤
      197 * (ν/r * Y^2) + base α L B P + error α L P * Z^2 := by
  have u : r^3*ν = α := by rw [v]; field_simp
  have i : r/ν = r^4/α := by rw [v]; field_simp
  have c : E^2/α ≤ B^2/α :=
    div_le_div_of_nonneg_right (sq_le_sq.mpr (e.trans (le_abs_self _))) a.le
  have j : r^4/α ≤ P^4/α := by gcongr
  have t : L*r^2*|Z| ≤ L*P^2*(1+Z^2) := by
    have o : |Z| ≤ 1+Z^2 := by nlinarith [sq_abs Z,sq_nonneg (|Z|-1)]
    gcongr
  rw [remainder,base,error,u,i]
  linear_combination c + L * e + Z^2 * j + t

theorem cube_axis {W G δ : ℝ} (h : 0 < r) (a : 0 < α) (v : ν = α/r^3)
    (l : 0 ≤ L) (e : |E| ≤ B) (k : r ≤ P) (w : 0 ≤ W)
    (g : |G| ≤ W*L*r^2) (b : |δ| ≤ 14*ν/r) (d X Y Z : ℝ) :
    axisCost W G ν r δ d X Y Z E ≤
      W * (197 * (ν/r * Y^2) + base α L B P + error α L P * Z^2) :=
  (axis_bound h (by rw [v]; positivity) w l g b d X Y Z E).trans
    (mul_le_mul_of_nonneg_left (cube_remainder h a v l e k Y Z) w)

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
