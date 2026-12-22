/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMakePlasmaRegion

/-! # Regularity of the Jacobian and frozen plasma field along a smooth path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


def jacPath (Φ : ℝ → Space ≃ₜ Space) (s : ℝ) (x : Space) := |(fderiv ℝ (Φ s) x).det|

def fieldPath (Φ : ℝ → Space ≃ₜ Space) (Y : Space → Space) (s : ℝ) (x : Space) :=
  pushField (Φ s) Y (Φ s x) - Y (Φ s x)

variable {Φ : ℝ → Space ≃ₜ Space}

theorem SmoothPath.reg (h : SmoothPath Φ) (s : ℝ) : ContDiff ℝ 1 (Φ s) :=
  (h.forward.comp (f := fun x : Space => (s,x)) (by fun_prop)).of_le (by norm_num)

theorem SmoothPath.nz (h : SmoothPath Φ) (s : ℝ) (x : Space) :
    (fderiv ℝ (Φ s) x).det ≠ 0 :=
  homeo_nz (Φ s) (h.reg s)
    ((h.backward.comp (f := fun y : Space => (s,y)) (by fun_prop)).of_le (by norm_num)) x

theorem SmoothPath.initial (h : SmoothPath Φ) (Y : Space → Space) (x : Space) :
    jacPath Φ 0 x = 1 ∧ fieldPath Φ Y 0 x = 0 := by
  have z : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ Space := by
    rw [show ⇑(Φ 0) = id from funext h.start,fderiv_id]
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  unfold fieldPath pushField jacPath
  rw [Homeomorph.symm_apply_apply,z,h.start]
  simp [di]

theorem SmoothPath.rates (h : SmoothPath Φ) {U : Set Space} {Y : Space → Space}
    (vac : VacuumField U Y) (x : Space) (hx : x ∈ U) :
    ContDiffAt ℝ 1 (fun p : ℝ × Space => jacPath Φ p.1 p.2) (0,x) ∧
    ContDiffAt ℝ 1 (fun p : ℝ × Space => fieldPath Φ Y p.1 p.2) (0,x) := by
  let F := fun p : ℝ × Space => Φ p.1 p.2
  let A := fun p : ℝ × Space => fderiv ℝ (Φ p.1) p.2
  have ca : ContDiff ℝ 1 A := by
    have c : ContDiff ℝ 2 (Function.uncurry (fun p : ℝ × Space => ⇑(Φ p.1))) :=
      h.forward.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact c.fderiv contDiff_snd (by norm_num)
  have cj : ContDiffAt ℝ 1 (fun p => |(A p).det|) (0,x) :=
    (spatial_det.comp ca).contDiffAt.abs (h.nz 0 x)
  have cy : ContDiffAt ℝ 1 Y x := (vac.analyticOnNhd _ hx).contDiffAt
  have cf : ContDiffAt ℝ 1 (Y ∘ F) (0,x) :=
    (show ContDiffAt ℝ 1 Y (F (0,x)) by simpa [F,h.start] using cy).comp _
      (h.forward.of_le (by norm_num)).contDiffAt
  refine ⟨cj,?_⟩
  simp only [fieldPath,pushField,Homeomorph.symm_apply_apply]
  exact ((cj.inv (abs_ne_zero.mpr (h.nz 0 x))).smul
    (ca.contDiffAt.clm_apply (cy.comp (0,x) contDiffAt_snd))).sub cf

end PlasmaLean.Circular.Construction.Flow.Persist
