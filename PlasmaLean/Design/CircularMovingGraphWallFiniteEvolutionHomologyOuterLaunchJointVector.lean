/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointComponent

/-! # Joint vector density along a smooth path -/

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

variable {Ψ : Space ≃ₜ Space} {o : CurvedFace} {W : Set Space} {L : ℝ → (Plane → Space) → ℝ}
open scoped ShapeCoefficient
namespace JointAction
variable (l : JointAction Ψ o W L)
include l

variable (r : RegularMove Ψ) (p : IsOpen W) (b : range (movedPoint Ψ o) ⊆ W)
include r p b


omit l in
theorem AtTime.sum_components {L : (Plane → Space) → ℝ} (hj : AtTime Ψ o W L) (e : Fin 3 → Space) (h : Fin 3 → Plane → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (h i)) (d : ∀ i, Periodic (h i)) :
    L (fun z => ∑ i, h i z • e i) = ∑ i, L (fun z => h i z • e i) := by
  have lifts (i : Fin 3) : ∃ Z : Space → Space, ∃ G : ShapeCoefficient, ContDiff ℝ 2 Z ∧
      EqOn Z 0 Wᶜ ∧ (∀ z, Z (movedPoint Ψ o z) = h i z • e i) ∧ ∀ x, G x = fderiv ℝ Z x := by
    obtain ⟨M,_,a⟩ := angular_lift_on o r p b (e i)
    obtain ⟨Z,w⟩ := a (h i) (c i) (d i)
    exact ⟨Z,M (h i),w⟩
  choose Z G s f q j using lifts
  obtain ⟨A,y⟩ := hj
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


theorem density :
    ∃ f : ℝ → Plane → Space, ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ z, ContDiffAt ℝ 3 (Function.uncurry f) (t,z)) ∧
      (∀ y z, o.toTestFace.map y = o.toTestFace.map z → f t y = f t z) ∧
      ∀ T : Plane → Space, ContDiff ℝ 2 T →
        (∀ y z, o.toTestFace.map y = o.toTestFace.map z → T y = T z) →
        L t T = ∫ z, ⟪f t z,T z⟫ ∂cellMeasure := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  choose M a using fun i => l.component r p b (e i)
  choose f j using fun i => (a i).representation
  let V := fun t z => ∑ i, f i t z • e i
  refine ⟨V,?_⟩
  filter_upwards [l.fixed,eventually_all.mpr j] with t ht g
  have c (i : Fin 3) : ContDiff ℝ 3 (f i t) := by
    rw [contDiff_iff_contDiffAt]
    exact fun z => ((g i).1 z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun z => ContDiffAt.sum (fun i _ => ((g i).1 z).smul (contDiffAt_const (c:=e i))),
    ?_,?_⟩
  · intro y z h
    apply Finset.sum_congr rfl
    intro i _
    rw [o.descends (g i).2.1.first (g i).2.1.second _ _ h]
  intro T u s
  let h := fun i z => ⟪e i,T z⟫
  have v (i) : ContDiff ℝ 2 (h i) := contDiff_const.inner ℝ u
  have d (i) : Periodic (h i) := periodic_face o (fun y z k => congrArg (⟪e i,·⟫) (s y z k))
  have m : T = fun z => ∑ i, h i z • e i := by
    funext z
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr (T z)).symm
  have w := ht.sum_components r p b e h v d
  rw [← m] at w
  have q (i) := (g i).2.2 (h i) (v i) (d i)
  simp_rw [w,q]
  rw [← integral_finsetSum (f:=fun i z => f i t z * h i z) _ (fun i _ => cell_integrable
    ((c i).continuous.mul (v i).continuous))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [V,sum_inner,real_inner_smul_left,h]

end JointAction

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
