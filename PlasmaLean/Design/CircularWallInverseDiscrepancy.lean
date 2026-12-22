/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumBulkLimit

/-! # Regularity of the inverse Piola discrepancy along a smooth deformation -/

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

theorem spatial_det : ContDiff ℝ 1 (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ 1
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

theorem inverse_discrepancy {D U : Set Space} {Y : Space → Space}
    (vac : VacuumField U Y) (sub : D ⊆ U)
    (Φ : ℝ → Space ≃ₜ Space) (id0 : ∀ x, Φ 0 x = x)
    (reg : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (inv : ContDiff ℝ 2 (fun p : ℝ × Space => (Φ p.1).symm p.2)) :
    (∀ x ∈ D, ContDiffAt ℝ 1 (fun p : ℝ × Space => (Y - pushField (Φ p.1).symm Y) p.2)
      (0,x)) ∧ (∀ x ∈ D, (Y - pushField (Φ 0).symm Y) x = 0) := by
  have idI : ⇑(Φ 0).symm = id := by
    funext x
    exact (Φ 0).injective (by rw [Homeomorph.apply_symm_apply,id0]; rfl)
  have z (x) : fderiv ℝ (Φ 0).symm x = ContinuousLinearMap.id ℝ Space := by
    rw [idI,fderiv_id]
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  constructor
  · intro x hx
    let F := fun p : ℝ × Space => Φ p.1 p.2
    let A := fun p : ℝ × Space => fderiv ℝ (Φ p.1).symm (F p)
    have ca : ContDiff ℝ 1 A := by
      have c : ContDiff ℝ 2 (Function.uncurry (fun p : ℝ × Space => ⇑(Φ p.1).symm)) :=
        inv.comp (contDiff_fst.fst.prodMk contDiff_snd)
      exact c.fderiv (reg.of_le (by norm_num)) (by norm_num)
    have det : ContDiffAt ℝ 1 (fun p => (A p).det) (0,x) :=
      (spatial_det.comp ca).contDiffAt
    have nz : (A (0,x)).det ≠ 0 := by simp [A,z,di]
    have cy : ContDiffAt ℝ 1 Y x := (vac.analyticOnNhd _ (sub hx)).contDiffAt
    have cf : ContDiffAt ℝ 1 (Y ∘ F) (0,x) :=
      (show ContDiffAt ℝ 1 Y (F (0,x)) by simpa [F,id0] using cy).comp _
        (reg.of_le (by norm_num)).contDiffAt
    exact (cy.comp (0,x) contDiffAt_snd).sub
      (((det.abs nz).inv (abs_ne_zero.mpr nz)).smul (ca.contDiffAt.clm_apply cf))
  · intro x _
    simp [pushField,z,id0,di]

end Persist

end PlasmaLean.Circular.Construction.Flow
