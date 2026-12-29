/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionEstimate
public import PlasmaLean.Design.CircularMovingGraphWallScaleFlux

/-! # Conjugating the material motion under spacetime dilation -/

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

namespace Scale

variable {L : ℝ} (pl : 0 < L) {D W : Set Space} {Φ : Space ≃ₜ Space}
    {R : ℝ → Space ≃ₜ Space} {t : ℝ} {B Y : Space → Space}

/-- Change the unit of length in both the initial and current space. -/
def conjugate (Φ : Space ≃ₜ Space) : Space ≃ₜ Space :=
  let d := (Homeomorph.smulOfNeZero L pl.ne' : Space ≃ₜ Space)
  d.symm.trans (Φ.trans d)

theorem conjugate_apply (Φ : Space ≃ₜ Space) (x : Space) :
    conjugate pl Φ x = L • Φ (Dilation.back L x) := rfl

theorem inverse (Φ : Space ≃ₜ Space) : (conjugate pl Φ).symm = conjugate pl Φ.symm := rfl

theorem back_apply (Φ : Space ≃ₜ Space) (x : Space) :
    Dilation.back L (conjugate pl Φ x) = Φ (Dilation.back L x) := by
  rw [conjugate_apply,Dilation.back,inv_smul_smul₀ pl.ne']

theorem back_symm (Φ : Space ≃ₜ Space) (x : Space) :
    Dilation.back L ((conjugate pl Φ).symm x) = Φ.symm (Dilation.back L x) :=
  back_apply pl Φ.symm x

theorem image (Φ : Space ≃ₜ Space) (D : Set Space) :
    conjugate pl Φ '' (Dilation.back L ⁻¹' D) = Dilation.back L ⁻¹' (Φ '' D) := by
  rw [(conjugate pl Φ).image_eq_preimage_symm,Φ.image_eq_preimage_symm]
  ext x
  simp only [mem_preimage,back_symm]

/-- Time is dilated by exactly the same factor as space. -/
def path (R : ℝ → Space ≃ₜ Space) (t : ℝ) : Space ≃ₜ Space :=
  conjugate pl (R (L⁻¹*t))

def paths (m : Paths) : Paths := ⟨path pl m.inner,path pl m.shell,path pl m.gap⟩

theorem path_apply (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    path pl R t x = L • R (L⁻¹*t) (Dilation.back L x) := rfl

theorem path_image (R : ℝ → Space ≃ₜ Space) (t : ℝ) (D : Set Space) :
    path pl R t '' (Dilation.back L ⁻¹' D) = Dilation.back L ⁻¹' (R (L⁻¹*t) '' D) :=
  image pl _ _

theorem regular (r : Regular R) : Regular (path pl R) :=
  (contDiff_const (c := L)).smul
    (r.comp (((contDiff_const (c := L⁻¹)).mul contDiff_fst).prodMk
      ((contDiff_const (c := L⁻¹)).smul contDiff_snd)))

theorem start (e : R 0 = Homeomorph.refl _) : path pl R 0 = Homeomorph.refl _ := by
  ext1 x
  rw [path_apply,mul_zero,e,Homeomorph.refl_apply,id_eq,Dilation.back,smul_inv_smul₀ pl.ne']
  rfl

theorem gradient_eq (Φ : Space ≃ₜ Space) (x : Space) :
    fderiv ℝ (conjugate pl Φ) x = fderiv ℝ Φ (Dilation.back L x) := by
  change fderiv ℝ (L • (fun y : Space => Φ (L⁻¹ • y))) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,smul_inv_smul₀ pl.ne']
  rfl

theorem F_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    Material.F (path pl R) t x = Material.F R (L⁻¹*t) (Dilation.back L x) :=
  gradient_eq pl _ _

theorem J_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    Material.J (path pl R) t x = Material.J R (L⁻¹*t) (Dilation.back L x) := by
  rw [Material.J,F_eq]
  rfl

theorem oriented (o : Oriented R (L⁻¹*t) D) :
    Oriented (path pl R) t (Dilation.back L ⁻¹' D) := by
  intro x hx
  rw [J_eq]
  exact o _ ((mapsTo_preimage (Dilation.back L) D).closure (by unfold Dilation.back; fun_prop) hx)

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
