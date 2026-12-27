/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallScaleStable

/-! # Covariant tests and the actual scaled plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Dilation


variable {L : ℝ} {D : Set Space} {T : Map3} {B Z A : Space → Space} {k : Label}

/-- A transported one-form carries the inverse length factor. -/
def covariant (L : ℝ) (A : Space → Space) := L⁻¹ • (A ∘ back L)

theorem covariant_test (h : ClosedTest (closure D) A) :
    ClosedTest (closure (back L ⁻¹' D)) (covariant L A) := by
  obtain ⟨U,op,sub,r,z⟩ := h
  have c : ContDiff ℝ 1 (back L) := by unfold back; fun_prop
  refine ⟨back L ⁻¹' U,op.preimage c.continuous,?_,contDiffOn_const.smul
    (r.comp c.contDiffOn (mapsTo_preimage _ _)),?_⟩
  · exact ((mapsTo_preimage (back L) D).closure c.continuous).mono_right sub
  intro x hx
  rw [covariant,fderiv_const_smul_field,Pi.smul_apply,Fields.CylAlgebra.curlOp_smul]
  change L⁻¹ • curlOp (fderiv ℝ (fun y => A (L⁻¹ • y)) x) = 0
  rw [fderiv_comp_smul,Fields.CylAlgebra.curlOp_smul,
    show curlOp (fderiv ℝ A (L⁻¹ • x)) = 0 from z _ hx,smul_zero,smul_zero]

theorem flux_scale (pl : 0 < L) (md : MeasurableSet D) (B A : Space → Space) :
    (∫ x in back L ⁻¹' D, ⟪B (back L x),covariant L A x⟫) =
      L^2 * ∫ x in D, ⟪B x,A x⟫ := by
  simp only [covariant,Pi.smul_apply,real_inner_smul_right,Function.comp_apply]
  rw [integral_const_mul,pull_volume pl md (fun x => ⟪B x,A x⟫)]
  field_simp

theorem face_flux_scale (pl : 0 < L) (T : Map3) (B A : Space → Space) (k : Label) :
    facePair (L • T) (B ∘ back L) (L • k) (covariant L A) = L^2 * facePair T B k A := by
  rw [pair_scale pl]
  simp only [facePair,covariant,Pi.smul_apply,Function.comp_apply,back,inv_smul_smul₀ pl.ne',
    real_inner_smul_right]
  simp_rw [mul_left_comm (k _) L⁻¹]
  rw [integral_const_mul]
  field_simp

theorem scaled_region (pl : 0 < L) (D : Set Space) :
    (fun x => L • x) '' D = back L ⁻¹' D := by
  ext x
  constructor
  · rintro ⟨y,m,rfl⟩
    simpa [back,inv_smul_smul₀ pl.ne'] using m
  · exact fun h => ⟨back L x,h,smul_inv_smul₀ pl.ne' _⟩

open Classical in
/-- The three side fields used by the scaled energy are precisely the
piecewise equilibrium used by the winding dilation. -/
theorem scaled_sides {K : Set Space} {l : ℝ} {j : Jet K 0} {A B G F : Map3}
    (v : TraceVacuum l j A B G F) (H : Space → Space) (p q L : ℝ) :
    v.field H ∘ back L =
      (back L ⁻¹' core v.R v.z).piecewise (v.F ∘ back L)
        ((back L ⁻¹' core v.S v.w).piecewise (v.G ∘ back L)
          ((H + v.correction.Y) ∘ back L)) ∧
    v.pressure p q ∘ back L =
      (back L ⁻¹' core v.R v.z).piecewise (fun _ => p)
        ((back L ⁻¹' core v.S v.w).piecewise (fun _ => q) (fun _ => 0)) := by
  constructor <;> funext x <;>
    simp [TraceVacuum.field,TraceVacuum.pressure,Set.piecewise]

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
