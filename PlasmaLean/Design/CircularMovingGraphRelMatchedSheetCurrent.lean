/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSheet

/-! # Uniform current estimate for the volume fraction and sheet convolutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}
variable {R : ℝ} {y n : Space}
variable {M : ℝ} {V : Space → Space}

def coreMinimum := lower * (1/2)^6 * tail (1/2)

theorem coreMinimum_pos : 0 < coreMinimum :=
  mul_pos (mul_pos lower_pos (by norm_num)) (tail_pos _)

theorem core (a : Rolling O R) (p : 0 < r) (u : r ≤ R)
    (d : infDist x O ≤ r/2) : coreMinimum ≤ fraction r O x :=
  mass_lower p (by norm_num : (1/2:ℝ) ∈ Ioc (0:ℝ) 1)
    (cap a p u (by norm_num) (by linarith))

def currentMaximum (M : ℝ) :=
  max upper (max (amplitude M) (amplitude M * tail 1 / coreMinimum))

theorem currentMaximum_pos (M : ℝ) : 0 < currentMaximum M :=
  lt_max_of_lt_left upper_pos

theorem Sheet.bound (h : Sheet O r M μ V) (a : Rolling O R)
    (p : 0 < r) (u : r ≤ R) {A B : ℝ} (c : A ≤ lower) (d : currentMaximum M ≤ B)
    (x : Space) : CurrentBound A B r (fraction r O x) ‖sheetCurrent r μ V x‖ := by
  obtain ⟨b,l⟩ := max_le_iff.mp d
  obtain ⟨i,j⟩ := max_le_iff.mp l
  by_cases t : x ∈ thickening r O
  · rcases le_or_gt (infDist x O) (r/2) with e|e
    · left
      have v := h.estimate p (x:=x) (s:=1) ⟨zero_lt_one,le_rfl⟩ (by simp [infDist_nonneg])
      exact v.trans (((div_le_iff₀ coreMinimum_pos).mp j).trans
        (mul_le_mul_of_nonneg_left (core a p u e) (upper_pos.le.trans b)))
    right
    have f := (mem_thickening_iff_infDist_lt a.nonempty).mp t
    have s : depth r O x ∈ Ioc (0:ℝ) (1/2) := by
      refine ⟨sub_pos.mpr ((div_lt_one p).mpr f),?_⟩
      have z : (1/2:ℝ) ≤ infDist x O/r := (le_div_iff₀ p).mpr (by linarith)
      unfold depth
      linarith
    have z : depth r O x ∈ Ioc (0:ℝ) 1 := ⟨s.1,by linarith [s.2]⟩
    have g := tail_pos (depth r O x)
    obtain ⟨k,m⟩ := tail_mass a p u s
    exact ⟨_,z,(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c (by positivity)) g.le).trans k,
      m.trans (mul_le_mul_of_nonneg_right b g.le),
      (h.estimate p z (depth_id p O x).le).trans (mul_le_mul_of_nonneg_right i g.le)⟩
  have y : x ∉ thickening r (closure O) := fun l => t
    ((mem_thickening_iff_infDist_lt a.nonempty).mpr (by
      rw [← infDist_closure]
      exact (mem_thickening_iff_infDist_lt a.nonempty.closure).mp l))
  left
  rw [no_current p h.support y,outside a p t,norm_zero,mul_zero,mul_zero]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
