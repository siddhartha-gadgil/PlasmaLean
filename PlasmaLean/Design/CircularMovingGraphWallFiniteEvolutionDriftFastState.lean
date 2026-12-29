/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftFastWindow

/-! # Small material perturbations despite large rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

variable {ε : ℝ}

theorem Slice.outside_speed (pt : 0 < T) (j : ∀ t ∈ Icc 0 T, Slice φ c P t)
    (ht : t ∈ Icc 0 T) (a : x ∉ transition φ) :
    ‖Material.velocity P t x‖ ≤ ‖c‖ := by
  have q : ∃ v : Space, ‖v‖ ≤ ‖c‖ ∧ ∀ t ∈ Icc 0 T, P t x = x + t • v := by
    by_cases m : φ x < 7/32
    · exact ⟨0,by simp,fun t ht => by simpa using ((j t ht).low _ m).1⟩
    have k : 25/32 < φ x := lt_of_not_ge (fun u => a ⟨le_of_not_gt m,u⟩)
    exact ⟨c,le_rfl,fun t ht => ((j t ht).high _ k).1⟩
  obtain ⟨v,o,k⟩ := q
  have z : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  have w := z.hasDerivWithinAt (s:=Icc 0 T) |>.congr k (k t ht)
  have u := uniqueDiffOn_Icc pt t ht
  rw [show Material.velocity P t x = v from
    ((rate_R (j t ht).regular t x).hasDerivWithinAt.derivWithin u).symm.trans (w.derivWithin u)]
  exact o

theorem Cut.short_rest (d : Cut φ D E) (s : Side (E \ D) B)
    (p : 0 < ε) (a : ‖c‖ < ε) (pt : 0 < T) (e : P 0 = Homeomorph.refl _)
    (w : Material.velocity P 0 = ramp φ c)
    (j : ∀ t ∈ Icc 0 T, Slice φ c P t) :
    ∃ τ ∈ Ioc 0 T, RestBound D B P (Icc 0 τ) ε := by
  have z := left_mem_Icc.mpr pt.le
  have r := (j 0 z).regular
  have f := d.window s r e p (fun x => by rw [w]; exact (ramp_norm _ _ _).trans_lt a)
  obtain ⟨τ,q,b⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem f (inter_mem (ge_mem_nhds pt)
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))))
  have i := Icc_subset_Icc_right (b := 0) (b (right_mem_Icc.mpr q.le)).2.1
  have speed (t) (ht : t ∈ Icc 0 τ) (x : Space) : ‖Material.velocity P t x‖ < ε := by
    by_cases hx : x ∈ transition φ
    · exact ((b ht).1 x hx).1
    exact (Slice.outside_speed pt j (i ht) hx).trans_lt a
  refine ⟨τ,⟨q,(b (right_mem_Icc.mpr q.le)).2.1⟩,speed,?_,?_,?_,?_⟩
  · intro t ht x
    have l := label_displacement_le r e (convex_Icc _ _) (left_mem_Icc.mpr q.le) ht
      (fun t ht => (speed t ht x).le)
    rw [abs_of_nonneg ht.1] at l
    exact l.trans_lt (mul_lt_of_lt_one_right p (b ht).2.2)
  · intro t ht x
    by_cases hx : x ∈ transition φ
    · simp only [density,Homeomorph.symm_apply_apply]
      exact ((b ht).1 x hx).2.1
    rw [((j _ (i ht)).unchanged d hx B).1,sub_self,abs_zero]
    exact p
  · intro t ht x
    by_cases hx : x ∈ transition φ
    · rw [← material_eq B ((j _ (i ht)).positive x)]
      exact ((b ht).1 x hx).2.2
    rw [((j _ (i ht)).unchanged d hx B).2,sub_self,norm_zero]
    exact p
  intro t ht x hx F
  have l : x ∉ transition φ := by
    intro u
    have y : φ x = 1 := d.core hx
    linarith only [y,u.2]
  exact ((j _ (i ht)).unchanged d l F).2

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
