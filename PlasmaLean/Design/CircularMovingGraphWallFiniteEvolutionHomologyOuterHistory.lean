/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTrace

/-! # Vacuum transport for two histories of the same moving surface -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


theorem joint_inverse (c : Regular R) (j : ∀ s x, 0 < Material.J R s x) :
    Regular (fun s => (R s).symm) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,y⟩
  obtain ⟨x,rfl⟩ := (R t).surjective y
  let f := fun p : ℝ × Space => (p.1,R p.1 p.2)
  let a := fderiv ℝ (fun p : ℝ × Space => R p.1 p.2) (t,x)
  let b := (ContinuousLinearMap.fst ℝ ℝ Space).prod a
  have h : Function.Injective b.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨s,z⟩ e
    change (s,a (s,z)) = (0,0) at e
    obtain ⟨rfl,k⟩ := Prod.mk.inj e
    have m : z = 0 := (invertible (j t x)).injective
      ((Relative.vertical c t x z).symm.trans (k.trans (map_zero _).symm))
    rw [m]
    rfl
  let L := (LinearEquiv.ofBijective b.toLinearMap
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv
  have r : ContDiffAt ℝ 2 f (t,x) := (contDiff_fst.prodMk c).contDiffAt
  have e : HasFDerivAt f (L : _ →L[ℝ] _) (t,x) :=
    hasFDerivAt_fst.prodMk (c.differentiable (by norm_num) (t,x)).hasFDerivAt
  refine (r.to_localInverse e (by norm_num)).snd.congr_of_eventuallyEq ?_
  filter_upwards [(r.hasStrictFDerivAt e (by norm_num)).eventually_right_inverse] with p hp
  exact (congrArg (fun z : ℝ × Space => (R z.1).symm z.2) hp.symm).trans
    ((R _).symm_apply_apply _)

/-- Chart histories starting with the same vacuum labels can exchange
their Maxwell equations if the evolving interface agrees as a set. -/
theorem history {P : ℝ → Space ≃ₜ Space} {A B : ℝ → Space → Space}
    (o : IsOpen E) (a : Regular R) (b : Regular P) (z : P 0 = R 0)
    (g : ∀ s, Chart W (A s) (R s))
    (h : ∀ s ∈ Icc (0:ℝ) 1, Chart W (B (s*t)) (P (s*t)) ∧
      P (s*t) '' frontier E = R (s*t) '' frontier E) :
    Track E W (R t) (P t) := by
  let Q := fun s => ((P (s*t)).trans (R (s*t)).symm).trans (R t)
  have d := joint_inverse a (fun s x => by
    rw [Material.J,Material.F,(g s).jac]
    exact (g s).pos x)
  have r : Regular (fun s => (P s).trans (R s).symm) := d.comp (contDiff_fst.prodMk b)
  have c : Regular Q := (g t).smooth.comp
    (r.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
  apply track_of_path o c
  · ext1 x
    simp [Q,z]
  · ext1 x
    simp [Q]
  intro s hs
  have i := h _ hs
  have b (S : Set Space) : (R (s*t)).symm '' (R (s*t) '' S) = S := by
    rw [← image_comp,(R _).symm_comp_self,image_id]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change R t ((R (s*t)).symm (P (s*t) x)) = x
    have e : (R (s*t)).symm x = x := (R _).symm_apply_eq.mpr ((g _).fixed hx).symm
    rw [i.1.fixed hx,id,e]
    exact (g _).fixed hx
  · change (R t ∘ (R (s*t)).symm ∘ P (s*t)) '' W = W
    rw [image_comp,image_comp,i.1.keep,← (g (s*t)).keep,b,(g _).keep,(g _).keep]
  change (R t ∘ (R (s*t)).symm ∘ P (s*t)) '' frontier E = _
  rw [image_comp,image_comp,i.2,b]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
