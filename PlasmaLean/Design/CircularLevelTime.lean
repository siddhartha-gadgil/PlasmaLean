/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformDirection

/-! # Hitting a prescribed level along a transverse line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology
open Fields Forms Contract
open scoped RealInnerProductSpace


variable {F : ℝ × ℝ → ℝ} {C : NNReal} {V : ℝ × ℝ} {b : ℝ}

def RisesAlong (F : ℝ × ℝ → ℝ) (V : ℝ × ℝ) (b : ℝ) : Prop :=
  ∀ q (s : ℝ), 0 ≤ s → s*b ≤ F (q+s • V) - F q

theorem RisesAlong.bound (h : RisesAlong F V b) (q : ℝ × ℝ) (s t : ℝ) :
    dist s t*b ≤ dist (F (q+s • V)) (F (q+t • V)) := by
  have aux (s t : ℝ) (le : t ≤ s) :
      dist s t*b ≤ dist (F (q+s • V)) (F (q+t • V)) := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    apply le_trans _ (le_abs_self _)
    simpa only [add_assoc,← add_smul,add_sub_cancel] using h (q+t • V) (s-t) (sub_nonneg.mpr le)
  rcases le_total t s with e|e
  · exact aux s t e
  rw [dist_comm,dist_comm (F _)]
  exact aux t s e

theorem RisesAlong.hit (h : RisesAlong F V b) (pb : 0 < b) (cf : Continuous F)
    (q : ℝ × ℝ) (y : ℝ) : ∃ t : ℝ, F (q+t • V) = y := by
  let r := |y-F q|/b
  have pr : 0 ≤ r := by unfold r; positivity
  have e : r*b = |y-F q| := div_mul_cancel₀ _ pb.ne'
  have up := h q r pr
  have low := h (q + (-r) • V) r pr
  rw [add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero] at low
  obtain ⟨t,_,eq⟩ := intermediate_value_Icc (neg_le_self pr)
    (f := fun t : ℝ => F (q+t • V)) (by fun_prop)
    (show y ∈ Icc (F (q+(-r) • V)) (F (q+r • V)) from
      ⟨by linarith [neg_le_abs (y-F q)],by linarith [le_abs_self (y-F q)]⟩)
  exact ⟨t,eq⟩

theorem RisesAlong.time_lipschitz (h : RisesAlong F V b) (pb : 0 < b)
    (lip : LipschitzWith C F) {D : NNReal} {G : ℝ × ℝ → ℝ} (lg : LipschitzWith D G)
    {T : ℝ × ℝ → ℝ} (hit : ∀ q, F (q+T q • V) = G q) :
    LipschitzWith ⟨((D:ℝ)+C)/b,by positivity⟩ T := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change _ ≤ ((D:ℝ)+C)/b * dist x y
  rw [div_mul_eq_mul_div,le_div_iff₀ pb,add_mul]
  apply le_trans (h.bound x (T x) (T y))
  rw [hit]
  apply le_trans (dist_triangle _ (G y) _)
  refine add_le_add (lg.dist_le_mul x y) ?_
  rw [← hit]
  apply le_trans (lip.dist_le_mul _ _)
  rw [dist_add_right,dist_comm x]

end PlasmaLean.Circular.Construction.Flow
