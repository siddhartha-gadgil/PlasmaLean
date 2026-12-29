/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleMaterial

/-! # Fixed-wall charts under spatial dilation -/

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

theorem conjugate_smooth (c : ContDiff ℝ 2 Φ) : ContDiff ℝ 2 (conjugate pl Φ) :=
  (contDiff_const (c := L)).smul (c.comp
    ((contDiff_const (c := L⁻¹)).smul contDiff_id))

theorem conjugate_chart {V : Space → Space} (h : Chart W V Φ) :
    Chart (Dilation.back L ⁻¹' W) (fun x => conjugate pl Φ x - x) (conjugate pl Φ) := by
  have a := conjugate_smooth pl h.smooth
  have b : ContDiff ℝ 2 (conjugate pl Φ).symm := conjugate_smooth pl h.backward
  have k : EqOn (conjugate pl Φ) id (Dilation.back L ⁻¹' W)ᶜ := by
    intro x hx
    rw [conjugate_apply,h.fixed (show Dilation.back L x ∈ Wᶜ from hx),id_eq,
      Dilation.back,smul_inv_smul₀ pl.ne']
    rfl
  have j (x) : (fderiv ℝ (conjugate pl Φ) x).det =
      pathJac (fun y => conjugate pl Φ y - y) 1 x := by
    rw [pathJac,one_smul,
      show (fun y => conjugate pl Φ y - y) = ⇑(conjugate pl Φ) - id from rfl,
      fderiv_sub (a.differentiable (by norm_num) x) differentiableAt_id,fderiv_id,
      add_sub_cancel]
  refine ⟨fun x => (add_sub_cancel x (conjugate pl Φ x)).symm,a,b,j,?_,k,?_⟩
  · intro x
    rw [← j,gradient_eq,h.jac]
    exact h.pos _
  rw [image,h.keep]

theorem chart (h : Chart W (displacement R (L⁻¹*t)) (R (L⁻¹*t))) :
    Chart (Dilation.back L ⁻¹' W) (displacement (path pl R) t) (path pl R t) :=
  conjugate_chart pl h

theorem launch {m : Paths} (h : Launch m) : Launch (paths pl m) :=
  ⟨start pl h.1,start pl h.2.1,start pl h.2.2⟩

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
