/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftTranslate

/-! # Quadratic cost of replacing corrected martingales by actual displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

variable {η : ℝ}

theorem square_young {x v C : ℝ} (u : 0 < η) (l : η ≤ 1) (ha : 0 < α)
    (a : α⁻¹ ≤ η ^ 2) (h : |x - v| ≤ C * α⁻¹) :
    |α * (x ^ 2 - v ^ 2)| ≤ η * (α * v ^ 2 + 2 * C ^ 2) := by
  have s : α * (x - v) ^ 2 ≤ C ^ 2 * η ^ 2 := by
    calc
      _ ≤ α * (C * α⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (by rw [← sq_abs]; gcongr) ha.le
      _ = C ^ 2 * α⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a (sq_nonneg _)
  have t := mul_le_of_le_one_left (show 0 ≤ α * (x - v) ^ 2 by positivity) l
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ u).mp
  · linarith only [s,mul_nonneg ha.le (sq_nonneg (x - v + η * v)),
      show 0 ≤ η * (α * (x - v) ^ 2) by positivity, sq_nonneg (C * η)]
  · linarith only [s,t,mul_nonneg ha.le (sq_nonneg (x - v - η * v))]

theorem square_vector {v : Fin 3 → ℝ} {C : ℝ} (u : 0 < η) (l : η ≤ 1) (ha : 0 < α)
    (a : α⁻¹ ≤ η ^ 2) (h : ∀ j, |coord j x - v j| ≤ C * α⁻¹) :
    |α * (‖x‖ ^ 2 - ∑ j, v j ^ 2)| ≤
      η * (α * (∑ j, v j ^ 2) + 6 * C ^ 2) := by
  rw [← coord_norm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum fun j _ => square_young u l ha a (h j)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
