/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPoleCurl
public import PlasmaLean.Design.CircularMovingTerminationField

/-! # The boundary integral equals the field of the terminating sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace

variable (i : CurvedFace)

open Newtonian

theorem sheet_flux {B : Space → Space} (cb : Continuous B) (tan : TangentTrace i.R i.z B)
    {y : Space} {r : ℝ} (pr : 0 < r) (sep : ∀ q, r ≤ ‖i.toTestFace.map q - y‖) (v : Space) :
    (∫ q, SmoothBoundary.flux i (tensor B (pole univ y pr).Y v) q ∂cellMeasure) =
      mass * ⟪i.terminatingField B y,v⟫ := by
  let K := (pole univ y pr).Y
  have eq (q) : inverseCube (y-i.toTestFace.map q) = K (i.toTestFace.map q) := by
    rw [show K (i.toTestFace.map q) = _ from (pole_outside univ y pr (sep q)).2,
      ← neg_sub (i.toTestFace.map q) y]
    simp only [inverseCube,norm_neg,smul_neg]
  let A := fun q => cross (i.terminatingCurrent B q) (inverseCube (y - i.toTestFace.map q))
  have cj : Continuous (i.terminatingCurrent B) :=
    (jac_cont i.toClockFace).smul ((crossBilinear.continuous.comp i.cn).clm_apply (cb.comp i.ak.continuous))
  have ca : Continuous A := by
    unfold A
    simp only [eq]
    exact (crossBilinear.continuous.comp cj).clm_apply ((pole univ y pr).cy.continuous.comp i.ak.continuous)
  have ig : Integrable A cellMeasure := by
    rw [cellMeasure,Measure.prod_restrict]
    exact (ca.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change _ = mass * ⟪(4*π)⁻¹ • (∫ q, A q ∂cellMeasure),v⟫
  rw [mass_eq_four_pi,real_inner_smul_left,mul_inv_cancel_left₀ (by positivity),real_inner_comm v _,← integral_inner ig]
  apply integral_congr_ae
  filter_upwards with q
  have h : ⟪B (i.toTestFace.map q),i.N q⟫ = 0 := by
    obtain ⟨u,hu⟩ := tan q
    exact hu ▸ i.normal q u
  change i.area q * ⟪tensor B K v (i.toTestFace.map q),i.N q⟫ = _
  rw [boundary_tensor _ _ _ _ _ h]
  rw [real_inner_comm _ v]
  simp only [A,eq,terminatingCurrent,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  simp
  ring

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
