/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPay

/-! # Concatenation of subluminal trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


theorem continue_curve (h : LipschitzOnWith v γ (Icc s t)) (st : s ≤ t) :
    ∃ g : ℝ → Space, LipschitzWith v g ∧ EqOn γ g (Icc s t) := by
  let clip (r : ℝ) := max (min r t) s
  have base : LipschitzWith 1 (fun r : ℝ => r) := LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have k : LipschitzWith 1 clip := (base.min_const t).max_const s
  have m (x) : clip x ∈ Icc s t := ⟨le_max_right _ _,max_le (min_le_right ..) st⟩
  refine ⟨γ ∘ clip,LipschitzWith.of_dist_le_mul fun x y => ?_,?_⟩
  · exact (h.dist_le_mul _ (m x) _ (m y)).trans (mul_le_mul_of_nonneg_left
      (by simpa using k.dist_le_mul x y) v.coe_nonneg)
  intro x hx
  simp only [Function.comp_apply,clip,min_eq_left hx.2,max_eq_left hx.1]

theorem join_curve {g : ℝ → Space} (l : LipschitzWith v g)
    (r : LipschitzWith v γ) (same : g s = γ s) :
    ∃ w : ℝ → Space, LipschitzWith v w ∧ EqOn w g (Iic s) ∧ EqOn w γ (Ici s) := by
  let w (x) := if x ≤ s then g x else γ x
  have a : EqOn w g (Iic s) := fun _ h => ite_eq_left h
  have b : EqOn w γ (Ici s) := by
    intro x hx
    rcases (mem_Ici.mp hx).eq_or_lt with i|i
    · subst x; exact (a le_rfl).trans same
    exact ite_eq_right (not_le.mpr i)
  refine ⟨w,LipschitzWith.of_dist_le_mul ?_,a,b⟩
  intro x y
  wlog d : x ≤ y generalizing x y
  · rw [dist_comm,dist_comm x y]
    exact this y x (le_of_not_ge d)
  by_cases j : y ≤ s
  · rw [a (d.trans j),a j]
    exact l.dist_le_mul _ _
  by_cases e : s ≤ x
  · rw [b e,b (e.trans d)]
    exact r.dist_le_mul _ _
  have f := le_of_not_ge e
  have h := le_of_not_ge j
  rw [a f,b h]
  refine (dist_triangle _ (g s) _).trans ?_
  apply (add_le_add (l.dist_le_mul x s) (show dist (g s) (γ y) ≤ (v:ℝ)*dist s y by
    rw [same]; exact r.dist_le_mul s y)).trans_eq
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr f),
    abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr d)]
  ring

theorem Budget.attains (u : Budget v D T W) (h : t ∈ Icc 0 T)
    (a : LipschitzWith v γ) : cost D t γ ≤ work v D t (γ t) := by
  have e : recenter t (γ t) γ = γ := funext fun y => sub_add_cancel _ _
  unfold work
  simpa only [e] using le_ciSup (u.bdd h (γ t)) (⟨γ,a⟩ : Curves v)

/-- The value at an endpoint pays for any preceding admissible leg,
including after a momentum redirection. -/
theorem Budget.advance (u : Budget v D T W) (a : LipschitzOnWith v γ (Icc s t))
    (ps : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    work v D s (γ s) + (∫ r in s..t, ‖D.val r (γ r)‖) ≤ work v D t (γ t) := by
  obtain ⟨g,l,h⟩ := continue_curve a st
  have n := curves_inhabited v
  apply le_sub_iff_add_le.mp
  refine ciSup_le fun y => le_sub_iff_add_le.mpr ?_
  let z := recenter s (γ s) y.val
  obtain ⟨w,a',b,c⟩ := join_curve (centered s (γ s) y.property) l
    (show z s = g s by simp only [z,recenter,sub_self,zero_add,h (left_mem_Icc.mpr st)])
  have e : Continuous (fun r => ‖D.val r (w r)‖) :=
    (D.cont.comp (continuous_id.prodMk a'.continuous)).norm
  have j := u.attains ⟨ps.trans st,ht⟩ a'
  rw [c st,← h (right_mem_Icc.mpr st)] at j
  refine le_trans (le_of_eq ?_) j
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (e.intervalIntegrable 0 s) (e.intervalIntegrable s t)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ps]
    intro r hr
    simp only [b hr.2]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le st]
  intro r hr
  simp only [c hr.1,h hr]

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
