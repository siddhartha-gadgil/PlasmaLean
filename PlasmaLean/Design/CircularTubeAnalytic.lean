/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeBounds

/-! # Analyticity of the determinant of the complex return derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem det_analytic {P : Angles → Angles} {x : Angles} (h : AnalyticAt ℂ P x) :
    AnalyticAt ℂ (fun y => (fderiv ℂ P y).det) x := by
  have det (L : Angles →L[ℂ] Angles) :
      L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have d : ContDiffAt ℂ ⊤ (fderiv ℂ P) x := (h.contDiffAt (n := ⊤)).fderiv_right (by simp)
  have a (v : Angles) := d.clm_apply (contDiffAt_const (c := v))
  simp_rw [det]
  exact ((((a (1,0)).fst.mul (a (0,1)).snd).sub
    ((a (0,1)).fst.mul (a (1,0)).snd))).analyticAt

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
