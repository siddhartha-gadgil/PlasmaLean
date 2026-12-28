/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerTotal

/-! # A short material slip is homotopic to the identity in its cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

/-- A single material map on a cell, with no assumption on its path
through diffeomorphisms. The smallness condition concerns only positions. -/
structure Slip (D : Set Space) (δ : ℝ) (T : Space ≃ₜ Space) : Prop where
  smooth : ContDiff ℝ 2 T
  keep : T '' D = D
  positive : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det
  near : ∀ x ∈ D, ‖T x - x‖ ≤ δ

namespace Endpoint

/-- A comparison of maps by a smooth homotopy staying in the cell.
Intermediate maps may collapse sets or move the boundary inward. -/
def Step (D : Set Space) (F G : Space → Space) : Prop :=
  ∃ P : ℝ × Space → Space, ContDiff ℝ 2 P ∧
    (fun x => P (0,x)) = F ∧ (fun x => P (1,x)) = G ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, P (t,x) ∈ D

/-- A smooth deformation that places the whole closed cell strictly
inside its open interior. -/
def Retreat (D : Set Space) : Prop :=
  ∃ R : ℝ × Space → Space, ContDiff ℝ 2 R ∧
    (∀ x, R (0,x) = x) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, R (t,x) ∈ D) ∧
    ∀ x ∈ closure D, R (1,x) ∈ interior D

/-- A single displacement tolerance suffices for every endpoint map,
independently of all spatial derivatives and all closed tests. -/
theorem Retreat.connect (r : Retreat D) (cp : IsCompact (closure D)) :
    ∃ δ > (0:ℝ), ∀ (T : Space ≃ₜ Space), Slip D δ T → Relation.EqvGen (Step D) id ⇑T := by
  obtain ⟨R,c,zero,stays,inside⟩ := r
  let F := fun x => R (1,x)
  have cf : ContDiff ℝ 2 F := c.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨δ,pδ,thick⟩ := cp.exists_cthickening_subset_open
    (isOpen_interior.preimage cf.continuous) (fun x hx => inside x hx)
  refine ⟨δ,pδ,fun T a => ?_⟩
  have ini : Step D id F := ⟨R,c,funext zero,rfl,stays⟩
  have fin : Step D T (F ∘ T) := by
    refine ⟨fun p => R (p.1,T p.2),c.comp (contDiff_fst.prodMk
      (a.smooth.comp contDiff_snd)),funext (fun x => zero (T x)),rfl,?_⟩
    intro t ht x hx
    exact stays t ht _ (a.keep ▸ mem_image_of_mem T hx)
  have mid : Step D F (F ∘ T) := by
    let Q := fun p : ℝ × Space => p.2 + p.1 • (T p.2 - p.2)
    have cq : ContDiff ℝ 2 Q := contDiff_snd.add (contDiff_fst.smul
      ((a.smooth.comp contDiff_snd).sub contDiff_snd))
    refine ⟨F ∘ Q,cf.comp cq,by simp [Q],by simp [Q,Function.comp_def],?_⟩
    intro t ht x hx
    apply interior_subset
    apply thick
    refine mem_cthickening_of_dist_le _ x _ _ (subset_closure hx) ?_
    simp only [Q,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (a.near x hx)
  exact .trans _ F _ (.rel _ _ ini)
    (.trans _ (F ∘ T) _ (.rel _ _ mid) (.symm _ _ (.rel _ _ fin)))

end Endpoint

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
