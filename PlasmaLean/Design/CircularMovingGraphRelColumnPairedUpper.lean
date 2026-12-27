/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedAdjusted

/-! # Upper bound in terms of the adjoint of the paired transport -/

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

variable {W : Y × Y → ℝ} {F : ℝ → Space} {η L P B α b : ℝ}

def adjoint (α η : ℝ) (W W' : Y × Y → ℝ) (V : Y → Y) (x : Y × Y) :=
  W' x + fderiv ℝ W x (pairedDrift V x) +
    coefficient α η x.1 * pairedAngular W x

def principal (α η : ℝ) (W W' : Y × Y → ℝ) (V : Y → Y) (U Q : Y → ℝ) (x : Y × Y) :=
  adjoint α η W W' V x * phi (radius η x.1) (increment η U x) +
    W x * |increment η Q x|

def upper (α η L B P : ℝ) (W W' : Y × Y → ℝ) (V : Y → Y) (U Q D : Y → ℝ)
    (C : Fin 3 → Y → ℝ) (x : Y × Y) :=
  principal α η W W' V U Q x + W x * |increment η D x| +
    expense η α L B P W U C x

theorem source_le {W R d q v : ℝ} (w : 0 ≤ W) (r : 0 < R) :
    W * n R d * (q+v) ≤ W*|q| + W*|v| := by
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ w
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (n_bound r d)).trans (abs_add_le _ _)

theorem upper_bound (w : Band η P L W) (a : 0 < α) (p : 0 < b)
    (q : b ≤ η) (e : ∀ z, ‖F z‖ ≤ B)
    (W' : Y × Y → ℝ) (V : Y → Y) (U Q D : Y → ℝ) (C : Fin 3 → Y → ℝ) (x : Y × Y) :
    adjusted η W W' (coefficient α b) U V Q D C F x ≤
      upper α η L B P W W' V U Q D C x := by
  have z := w.joint_bound a p q e U C x
  have g := source_le (d:=increment η U x) (q:=increment η Q x)
    (v:=increment η D x) (w.nonneg x) (radius_pos η x.1)
  simp only [adjusted,upper,principal,adjoint]
  linear_combination z + g + phi (radius η x.1) (increment η U x) * (w.change_core α p q x)

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
