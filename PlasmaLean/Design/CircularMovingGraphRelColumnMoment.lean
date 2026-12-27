/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSplit
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembertRay

/-! # Weights for the null and stationary current moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

def Mode (σ : ℝ) (j : Fin 3) : Prop := |σ| = 1 ∨ σ = 0 ∧ j = 2

def weight (m q : Fin 6 → ℝ) (σ : ℝ) (j : Fin 3) (i : Fin 6) (p : Space) :=
  if σ = 0 then -q i else q i * V (m i) p j / (σ - V (m i) p 2)

variable {m q : Fin 6 → ℝ} {σ : ℝ} {j : Fin 3}

theorem denom (pm : ∀ i, 0 < m i) (h : |σ| = 1) (i : Fin 6) (p : Space) :
    σ - V (m i) p 2 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  rw [e, ← Real.norm_eq_abs] at h
  exact ((PiLp.norm_apply_le (V (m i) p) 2).trans_lt (Pulse.Retarded.sublight (pm i) p)).ne h

theorem weight_smooth (pm : ∀ i, 0 < m i) (h : Mode σ j) (i : Fin 6) :
    ContDiff ℝ ∞ (weight m q σ j i) := by
  unfold weight
  by_cases z : σ = 0
  · simp [z,contDiff_const]
  simp only [ite_eq_right z]
  have d (l : Fin 3) : ContDiff ℝ ∞ (fun p => V (m i) p l) :=
    (EuclideanSpace.proj l : Space →L[ℝ] ℝ).contDiff.comp (V_smooth (pm i))
  exact (contDiff_const.mul (d _)).div (contDiff_const.sub (d _))
    (denom pm (h.resolve_right fun w => z w.1) i)

theorem weight_mul (pm : ∀ i, 0 < m i) (h : Mode σ j) (i : Fin 6) (p : Space) :
    weight m q σ j i p * (σ - V (m i) p 2) = q i * V (m i) p j := by
  by_cases z : σ = 0
  · have e := (h.resolve_left (by simp [z])).2
    simp [weight,z,e]
  rw [weight,ite_eq_right z,div_mul_cancel₀ _ (denom pm (h.resolve_right fun w => z w.1) i p)]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
