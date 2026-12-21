/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidConstruction

/-! # Uniqueness along a compact analytic trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Picard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem unique {V : E → E} {g f : ℝ → E}
    (eq : f 0 = g 0)
    (df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (V (f t)) t)
    (dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (V (g t)) t)
    (an : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ V (f t)) : f 1 = g 1 := by
  have cf : ContinuousOn f (Icc 0 1) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 1) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  have closed : IsClosed ({x | f x = g x} ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq cf cg
  suffices sub : Icc (0:ℝ) 1 ⊆ {x | f x = g x} from sub (right_mem_Icc.mpr zero_le_one)
  apply closed.Icc_subset_of_forall_exists_gt eq
  rintro t ⟨(he : f t = g t),ht,ht'⟩ y hy
  have mem : t ∈ Icc (0:ℝ) 1 := ⟨ht,ht'.le⟩
  obtain ⟨K,U,hn,lip⟩ := (an t mem).contDiffAt.exists_lipschitzOnWith
  have near := ((df t mem).continuousAt.eventually (eventually_mem_set.mpr hn)).and
    ((dg t mem).continuousAt.eventually (eventually_mem_set.mpr (he ▸ hn : U ∈ 𝓝 (g t))))
  obtain ⟨ε,ep,h⟩ := Metric.eventually_nhds_iff_ball.mp near
  obtain ⟨b,tb,hb⟩ := exists_between (lt_min (lt_min ht' (show t < y from hy))
    (lt_add_of_pos_right t ep))
  have sub : Icc t b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht (lt_min_iff.mp
    (lt_min_iff.mp hb).1).1.le
  have ok (w) (hw : w ∈ Ico t b) := h w (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hw.1],hw.2.trans (lt_min_iff.mp hb).2⟩)
  refine ⟨b,?_,tb,(lt_min_iff.mp (lt_min_iff.mp hb).1).2.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => U)
    (fun _ _ => lip) (cf.mono sub) (fun w hw => (df w (sub (Ico_subset_Icc_self hw))).hasDerivWithinAt)
    (fun w hw => (ok w hw).1) (cg.mono sub)
    (fun w hw => (dg w (sub (Ico_subset_Icc_self hw))).hasDerivWithinAt)
    (fun w hw => (ok w hw).2) he (right_mem_Icc.mpr tb.le)

end Picard

end PlasmaLean.Circular.Construction.Flow
