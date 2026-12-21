/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Monotonicity of linear interpolation on the complementary intervals of a set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

structure Bracket (S : Set ℝ) (x : ℝ) where
  l : ℝ
  r : ℝ
  left : l ∈ S
  right : r ∈ S
  mem : x ∈ Icc l r
  lower : ∀ y ∈ S, y ≤ x → y ≤ l
  upper : ∀ y ∈ S, x ≤ y → r ≤ y

namespace Bracket

variable {S : Set ℝ} {x y : ℝ}

def weight (d : Bracket S x) := (x-d.l)/(d.r-d.l)

def eval (d : Bracket S x) (f : ℝ → ℝ) :=
  (1-d.weight)*f d.l + d.weight*f d.r

theorem unit (d : Bracket S x) : d.weight ∈ Icc 0 1 := by
  rcases (d.mem.1.trans d.mem.2).eq_or_lt with eq|lt
  · simp [weight,eq]
  have h := sub_pos.mpr lt
  exact ⟨div_nonneg (sub_nonneg.mpr d.mem.1) h.le,
    (div_le_one h).mpr (sub_le_sub_right d.mem.2 _)⟩

theorem linear (d : Bracket S x) : d.eval id = x := by
  rcases (d.mem.1.trans d.mem.2).eq_or_lt with eq|lt
  · have e := le_antisymm d.mem.2 (eq ▸ d.mem.1 : d.r ≤ x)
    simp [eval,weight,eq,e]
  have h := (sub_pos.mpr lt).ne'
  simp only [eval,weight,id_eq]
  field_simp
  ring

theorem agree (d : Bracket S x) (f : ℝ → ℝ) (hx : x ∈ S) : d.eval f = f x := by
  have a := le_antisymm d.mem.1 (d.lower x hx le_rfl)
  have b := le_antisymm (d.upper x hx le_rfl) d.mem.2
  simp [eval,weight,a,b]

private theorem bounds (d : Bracket S x) {f : ℝ → ℝ} (mf : MonotoneOn f S) :
    f d.l ≤ d.eval f ∧ d.eval f ≤ f d.r := by
  have h := sub_nonneg.mpr (mf d.left d.right (d.mem.1.trans d.mem.2))
  unfold eval
  constructor
  · linarith [mul_nonneg d.unit.1 h]
  · linarith [mul_nonneg (sub_nonneg.mpr d.unit.2) h]

theorem mono (d : Bracket S x) (e : Bracket S y) {f : ℝ → ℝ}
    (mf : MonotoneOn f S) (xy : x ≤ y) : d.eval f ≤ e.eval f := by
  rcases le_or_gt d.r e.l with sep|overlap
  · exact (d.bounds mf).2.trans ((mf d.right e.left sep).trans (e.bounds mf).1)
  have ex : e.l < x := lt_of_not_ge fun bad =>
    overlap.not_ge (d.upper e.l e.left bad)
  have dy : y < d.r := lt_of_not_ge fun bad =>
    overlap.not_ge (e.lower d.r d.right bad)
  have lo := le_antisymm (e.lower d.l d.left (d.mem.1.trans xy)) (d.lower e.l e.left ex.le)
  have hi := le_antisymm (d.upper e.r e.right (xy.trans e.mem.2)) (e.upper d.r d.right dy.le)
  have wt : d.weight ≤ e.weight := by
    simp only [weight,← lo,← hi]
    exact div_le_div_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (d.mem.1.trans d.mem.2))
  have hf := mf d.left d.right (d.mem.1.trans d.mem.2)
  simp only [eval,← lo,← hi]
  linarith [mul_nonneg (sub_nonneg.mpr wt) (sub_nonneg.mpr hf)]

end Bracket
end PlasmaLean.Circular.CoilControl
