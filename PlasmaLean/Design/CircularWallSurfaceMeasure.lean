/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # The surface term as an integral over a product cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

def cellMeasure : Measure Plane :=
  (volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioc (0:ℝ) (2*π)))

instance : IsFiniteMeasure cellMeasure := by
  unfold cellMeasure
  infer_instance

theorem cell_integrable {f : Label} (cf : Continuous f) : Integrable f cellMeasure := by
  rw [cellMeasure,Measure.prod_restrict]
  exact (cf.continuousOn.integrableOn_compact (μ := volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem CurvedFace.jump_cont (i : CurvedFace) : Continuous i.jump := by
  have cu : Continuous i.U := i.frame.choose_spec.choose_spec.1.continuous
  have cv : Continuous i.V := i.frame.choose_spec.choose_spec.2.1.continuous
  have ck : Continuous (fderiv ℝ (fderiv ℝ i.toTestFace.map)) := i.ak.fderiv.fderiv.continuous
  exact (((ck.clm_apply cu).clm_apply cu).inner i.cn).sub
    (((ck.clm_apply cv).clm_apply cv).inner i.cn)

theorem CurvedFace.term_eq (i : CurvedFace) {f : Label} (cf : Continuous f) :
    i.term (fun q => (f q : ℂ)) =
      ((2*π)⁻¹)^2 * ∫ q, i.area q * i.jump q * (f q)^2 ∂cellMeasure := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have h := cell_integrable ((ca.mul i.jump_cont).mul (cf.pow 2))
  simp only [term,surfaceTerm,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    intervalIntegral.integral_of_le two_pi_pos.le]
  congr 1
  exact (integral_prod _ h).symm

end Persist

end PlasmaLean.Circular.Construction.Flow
