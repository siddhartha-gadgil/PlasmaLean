/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellBound
public import PlasmaLean.Design.CircularShellSmall
public import PlasmaLean.Design.CircularShellDescend
public import PlasmaLean.Design.CircularShellHomeo
public import PlasmaLean.Design.CircularStressStackWeak

/-! # Ambient extension of small changes in a parametrized embedded torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData Stress

variable {R z S w : ℝ → ℝ → ℝ} {V : Set Space}

def C1Move (K Y : Plane → Space) (δ : ℝ) :=
  ∀ q, ‖Y q - K q‖ ≤ δ ∧ ‖fderiv ℝ Y q - fderiv ℝ K q‖ ≤ δ

theorem ambient_move (i : EmbeddedTorus R z) (op : IsOpen V) (sub : range (torusMap R z) ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      C1Move (torusMap R z) (torusMap S w) δ →
      ∃ e : Space ≃ₜ Space, e '' range (torusMap R z) = range (torusMap S w) ∧
        ∀ x ∉ V, e x = x := by
  obtain ⟨κ,pk,move⟩ := small_move i.periodicTorus.isCompact_range_torusMap op sub
  obtain ⟨ε,pe,bd⟩ := embedded_bound i pk
  refine ⟨min κ ε,lt_min pk pe,?_⟩
  intro S w o close
  obtain ⟨f,hf⟩ := descend i o
  have val (x) (hx : x ∈ range (torusMap R z)) : ‖f x‖ ≤ min κ ε := by
    obtain ⟨q,rfl⟩ := hx
    rw [hf]
    exact (close q).1
  have small : SmallOn (range (torusMap R z)) (torusMap R z) f ε := by
    refine ⟨fun x hx => (val x hx).trans (min_le_right _ _),?_⟩
    intro p q
    rw [hf,hf,dist_eq_norm,dist_eq_norm]
    have a := i.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)
    have b := o.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num)
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => torusMap S w u - torusMap R z u)
      (fun x _ => (b x).sub (a x)) _ convex_univ (mem_univ _) (mem_univ _)
    intro x _
    rw [fderiv_fun_sub (b x) (a x)]
    exact (close x).2.trans (min_le_right _ _)
  obtain ⟨e,agree,fix⟩ := move f (fun x hx => (val x hx).trans (min_le_left _ _))
    (fun x hx y hy => bd f small (x,y) ⟨hx,hy⟩)
  refine ⟨e,?_,fix⟩
  rw [← range_comp]
  apply congrArg range
  funext p
  rw [Function.comp_apply,agree _ (mem_range_self _),hf,add_sub_cancel]

end Persist

end PlasmaLean.Circular.Construction.Flow
