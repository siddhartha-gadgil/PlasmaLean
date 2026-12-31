/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedColdTail

/-! # Uniform current suppression by a fixed physical thickness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {s t A B : ℝ}

variable {w j P η : ℝ}

/-- Away from the exponentially thin tail the current is bounded by
mass divided by thickness. In the tail the surface integral only gives
a mollifier bound, while volume has the extra sixth power. -/
def CurrentBound (A B w t j : ℝ) : Prop :=
  w * j ≤ B * t ∨ ∃ s ∈ Ioc (0:ℝ) 1,
    A * s ^ 6 * tail s ≤ t ∧ t ≤ B * tail s ∧ w * j ≤ B * tail s

def gain (A B : ℝ) := B + (2*(B+30))^6 * B / A

theorem current_control (h : t ∈ Icc (0:ℝ) 1) (a : 0 < A) (b : 0 < B)
    (e : CurrentBound A B w t j) :
    w * (cold t * j) ≤ gain A B * t := by
  rw [mul_left_comm]
  unfold gain
  rw [add_mul]
  have p := h.1
  rcases e with g|⟨s,m,l,r,z⟩
  · apply (mul_le_mul_of_nonneg_left g (cold_range h).1.le).trans
    exact (mul_le_of_le_one_left (by positivity) (cold_range h).2).trans
      (le_add_of_nonneg_right (by positivity))
  have tpos := lt_of_lt_of_le (mul_pos (mul_pos a (pow_pos m.1 6)) (tail_pos s)) l
  apply le_add_of_nonneg_of_le (by positivity)
  have u := cold_suppression m ⟨tpos,h.2⟩ b r
  apply (mul_le_mul_of_nonneg_left z (cold_range h).1.le).trans
  apply (mul_le_mul_of_nonneg_right u (mul_pos b (tail_pos s)).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity :
    0 ≤ (2 * (B + 30)) ^ 6 * B / A))
  field_simp
  exact le_rfl

def width (A B η : ℝ) := gain A B / (η * A)

theorem width_pos (a : 0 < A) (b : 0 < B) (i : 0 < η) : 0 < width A B η := by
  unfold width gain
  positivity

theorem cold_current (h : t ∈ Icc (0:ℝ) 1) (a : 0 < A) (b : 0 < B)
    (i : 0 < η) (e : CurrentBound A B w t j) (l : A*t ≤ P) (u : width A B η ≤ w) :
    cold t * j ≤ η * P := by
  have r := (div_le_iff₀ (mul_pos i a)).mp u
  apply le_of_mul_le_mul_left _ ((width_pos a b i).trans_le u)
  apply (current_control h a b e).trans
  apply (mul_le_mul_of_nonneg_right r h.1).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l i.le)
    ((width_pos a b i).le.trans u)

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
