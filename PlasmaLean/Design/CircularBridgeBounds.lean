/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBridgeOrder

/-! # Bounds preserved by gap interpolation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

namespace Bracket
variable {S : Set ℝ} {x y : ℝ}

theorem eval_sub (d : Bracket S x) (f : ℝ → ℝ) (l : ℝ) :
    d.eval (fun u => f u - l*u) = d.eval f - l*x := by
  have h := d.linear
  simp only [eval,id_eq] at h
  simp only [eval]
  linear_combination -l*h

theorem slope (d : Bracket S x) (e : Bracket S y) {l L : ℝ} {f : ℝ → ℝ}
    (ord : ∀ u ∈ S, ∀ v ∈ S, u ≤ v →
      l*(v-u) ≤ f v - f u ∧ f v - f u ≤ L*(v-u)) (xy : x ≤ y) :
    l*(y-x) ≤ e.eval f - d.eval f ∧ e.eval f - d.eval f ≤ L*(y-x) := by
  have lower : MonotoneOn (fun u => f u - l*u) S := by
    intro u hu v hv uv
    linarith [(ord u hu v hv uv).1]
  have upper : MonotoneOn (fun u => -f u - (-L)*u) S := by
    intro u hu v hv uv
    linarith [(ord u hu v hv uv).2]
  have a := d.mono e lower xy
  have b := d.mono e upper xy
  rw [d.eval_sub,e.eval_sub] at a
  rw [d.eval_sub (fun u => -f u),e.eval_sub (fun u => -f u)] at b
  simp only [eval] at a b ⊢
  constructor <;> linarith

theorem bound (d : Bracket S x) {M : ℝ} {f : ℝ → ℝ} (bd : ∀ u ∈ S, |f u| ≤ M) :
    |d.eval f| ≤ M := by
  have hl := mul_le_mul_of_nonneg_left (bd d.l d.left) (sub_nonneg.mpr d.unit.2)
  have hr := mul_le_mul_of_nonneg_left (bd d.r d.right) d.unit.1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr d.unit.2),abs_of_nonneg d.unit.1]
  linarith

end Bracket
end PlasmaLean.Circular.CoilControl
