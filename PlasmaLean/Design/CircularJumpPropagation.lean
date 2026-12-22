/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadAlignment

/-! # Propagation of a zero along a linear differential equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

theorem line_zero_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (df : Differentiable ℝ f) (b : ℝ → E →L[ℝ] E) (cb : Continuous b)
    (eq : ∀ t, deriv f t = b t (f t)) (hz : f 0 = 0) : ∀ t, f t = 0 := by
  intro t
  by_cases h : t = 0
  · rwa [h]
  have pos := abs_pos.mpr h
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn
    cb.continuousOn
  let L : NNReal := ⟨|M|,abs_nonneg _⟩
  have lip (u : ℝ) (hu : u ∈ Ioo (-|t|) |t|) : LipschitzWith L (b u) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [← map_sub]
    exact ((b u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hm u (Ioo_subset_Icc_self hu)).trans (le_abs_self _)) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc (s := fun _ => univ) (v := fun u => b u)
    (f := f) (g := fun _ => 0)
    (fun u hu => (lip u hu).lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-|t|) |t| from ⟨neg_lt_zero.mpr pos,pos⟩)
    df.continuous.continuousOn (fun u _ => (eq u) ▸ (df u).hasDerivAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun u _ => by simpa using hasDerivAt_const u (0:E)) (fun _ _ => mem_univ _)
    hz (show t ∈ Icc (-|t|) |t| from ⟨neg_abs_le _,le_abs_self _⟩)

theorem line_zero {f : ℝ → ℝ} (df : Differentiable ℝ f) (b : ℝ → ℝ) (cb : Continuous b)
    (eq : ∀ t, deriv f t = b t * f t) (hz : f 0 = 0) : ∀ t, f t = 0 :=
  line_zero_vector df (fun t => b t • ContinuousLinearMap.id ℝ ℝ)
    (cb.smul continuous_const) eq hz

end Persist

end PlasmaLean.Circular.Construction.Flow
