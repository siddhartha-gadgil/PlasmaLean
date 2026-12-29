/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchComponent

/-! # Vector-valued boundary densities for every angular action -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {Ψ : Space ≃ₜ Space} {o : CurvedFace} {W : Set Space} {L : (Plane → Space) → ℝ}
open scoped ShapeCoefficient
namespace AngularAction
variable (l : AngularAction Ψ o W L)
include l

variable (r : RegularMove Ψ) (p : IsOpen W) (b : range (movedPoint Ψ o) ⊆ W)
include r p b


theorem sum_components (e : Fin 3 → Space) (h : Fin 3 → Plane → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (h i)) (d : ∀ i, Periodic (h i)) :
    L (fun z => ∑ i, h i z • e i) = ∑ i, L (fun z => h i z • e i) := by
  have lifts (i : Fin 3) : ∃ Z : Space → Space, ∃ G : ShapeCoefficient, ContDiff ℝ 2 Z ∧
      EqOn Z 0 Wᶜ ∧ (∀ z, Z (movedPoint Ψ o z) = h i z • e i) ∧ ∀ x, G x = fderiv ℝ Z x := by
    obtain ⟨M,_,a⟩ := angular_lift_on o r p b (e i)
    obtain ⟨Z,w⟩ := a (h i) (c i) (d i)
    exact ⟨Z,M (h i),w⟩
  choose Z G s f q j using lifts
  obtain ⟨A,y⟩ := l.fixed
  let T := fun x => ∑ i, Z i x
  have t : ContDiff ℝ 2 T := ContDiff.sum (fun i _ => s i)
  have u : EqOn T 0 Wᶜ := by
    intro x hx
    simp [T,fun i => f i hx]
  have a (x : Space) : (∑ i, G i) x = fderiv ℝ T x := by
    dsimp only [T]
    rw [sum_apply,
      fderiv_fun_sum (fun i _ => (s i).differentiable (by norm_num) x)]
    exact Finset.sum_congr rfl (fun i _ => j i x)
  have o := y T t u _ a
  rw [map_sum] at o
  have v (i : Fin 3) : A (G i) = L (fun z => h i z • e i) := by
    simpa only [Function.comp_def,q] using (y (Z i) (s i) (f i) _ (j i)).symm
  simpa only [T,Function.comp_def,q,v] using o

/-- A C⁵ vector field represents the action on every single-valued
C² boundary vector. In particular, tangential tests are included. -/
theorem vector_density :
    ∃ f : Plane → Space, ContDiff ℝ 5 f ∧
      (∀ y z, o.toTestFace.map y = o.toTestFace.map z → f y = f z) ∧
      ∀ T : Plane → Space, ContDiff ℝ 2 T →
        (∀ y z, o.toTestFace.map y = o.toTestFace.map z → T y = T z) →
        L T = ∫ z, ⟪f z,T z⟫ ∂cellMeasure := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  choose f c d j using fun i => l.component_density r p b (e i)
  let V := fun z => ∑ i, f i z • e i
  refine ⟨V,ContDiff.sum (fun i _ => (c i).smul contDiff_const),?_,?_⟩
  · intro y z h
    apply Finset.sum_congr rfl
    intro i _
    rw [o.descends (d i).first (d i).second _ _ h]
  intro T t s
  let h := fun i z => ⟪e i,T z⟫
  have v (i) : ContDiff ℝ 2 (h i) := contDiff_const.inner ℝ t
  have u (i) : Periodic (h i) := periodic_face o (fun y z k => congrArg (⟪e i,·⟫) (s y z k))
  have m : T = fun z => ∑ i, h i z • e i := by
    funext z
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr (T z)).symm
  have a := l.sum_components r p b e h v u
  rw [← m] at a
  have q (i) := j i (h i) (v i) (u i)
  simp_rw [a,q]
  rw [← integral_finsetSum (f:=fun i z => f i z * h i z) _ (fun i _ => cell_integrable
    ((c i).continuous.mul (v i).continuous))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [V,sum_inner,real_inner_smul_left,h]

end AngularAction

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
