/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingFluxOrientation
public import PlasmaLean.Design.CircularStackMeridianPeriod
public import PlasmaLean.Design.CircularMovingGraphWallCoilMinimum

/-! # Oriented meridional periods from one-sided vacuum traces -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace Meridian

open scoped Classical


variable {B : Space → Space} {i : CurvedFace} {σ : ℝ}

/-- This convention orients a poloidal parameter followed by increasing
azimuth towards the inward normal. Both signs are fixed by the charts. -/
def Orientation (i : CurvedFace) (σ : ℝ) :=
  |σ| = 1 ∧ ∀ q, cross (fderiv ℝ i.toTestFace.map q (1,0))
    (fderiv ℝ i.toTestFace.map q (0,1)) = (σ * i.area q) • i.N q

theorem inward (o : Orientation i σ) (q) :
    i.area q • i.N q = σ •
      cross (fderiv ℝ i.toTestFace.map q (1,0)) (fderiv ℝ i.toTestFace.map q (0,1)) := by
  have sq : σ * σ = 1 := by rw [←sq,←sq_abs,o.1,one_pow]
  rw [o.2,smul_smul,←mul_assoc,sq,one_mul]

/-- Curl vanishing on the face is enough. No continuation as a vacuum
field to the other side of the sheet is used. -/
theorem period (i : CurvedFace) (cb : ContDiff ℝ 1 B)
    (z : ∀ x ∈ range i.toTestFace.map, fieldCurl B x = 0) (t φ : ℝ) :
    poloidalPeriod B i.R i.z t = poloidalPeriod B i.R i.z φ := by
  have h := i.periodic_c2
  have m : ∀ p, torusMap i.R i.z p ∈ (univ : Set Space) := fun _ => trivial
  obtain ⟨χ,k⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (h.differentiable_torusForm isOpen_univ cb.contDiffOn m).differentiableOn
    (fun p _ x y => by
      have s : IsSymmSndFDerivAt ℝ (torusMap i.R i.z) p :=
        h.contDiff_torusMap.contDiffAt.isSymmSndFDerivAt
          (by rw [minSmoothness_of_isRCLikeNormedField])
      rw [h.fderiv_torusForm_apply isOpen_univ cb.contDiffOn m,
        h.fderiv_torusForm_apply isOpen_univ cb.contDiffOn m,s.eq x y,
        inner_apply_symm_of_curlOp_eq_zero (show fieldCurl B (torusMap i.R i.z p) = 0 from z _ (mem_range_self p))])
  exact h.poloidalPeriod_eq_of_potential (fun _ => cb.continuous.continuousAt)
    (fun p => k p (mem_univ p)) t φ

private theorem cross_inner (b ξ u w : Space) :
    ⟪cross b ξ, cross u w⟫ = ⟪b, u⟫ * ⟪ξ, w⟫ - ⟪b, w⟫ * ⟪ξ, u⟫ := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Flux against the angular one-form reads the signed circulation. -/
theorem flux_period (o : Orientation i σ) (pos : ∀ a b, 0 < i.R a b)
    (cb : ContDiff ℝ 1 B) (z : ∀ x ∈ range i.toTestFace.map, fieldCurl B x = 0)
    (φ : ℝ) :
    (∫ q, SmoothBoundary.flux i (fun x => cross (B x) (longitudeField x)) q ∂cellMeasure) =
      (2*π) * (σ * Stress.meridional i.toTestFace.map B φ) := by
  let f := fun q => torusForm B i.R i.z q (1,0)
  have cf : Continuous f := (i.periodic_c2.continuous_torusForm (B := B)
    (fun _ => cb.continuous.continuousAt)).clm_apply
      continuous_const
  have orient := inward o
  have trace : SmoothBoundary.flux i (fun x => cross (B x) (longitudeField x)) = fun q => σ * f q := by
    funext q
    let D := fderiv ℝ i.toTestFace.map q
    have pull (v) : ⟪longitudeField (i.toTestFace.map q),D v⟫ = v.2 :=
      DFunLike.congr_fun (i.longitude_pull pos q) v
    unfold SmoothBoundary.flux
    rw [← real_inner_smul_right,orient,real_inner_smul_right,cross_inner]
    change σ * (⟪B (i.toTestFace.map q), D (1,0)⟫ * ⟪longitudeField (i.toTestFace.map q),D (0,1)⟫ -
      ⟪B (i.toTestFace.map q),D (0,1)⟫ * ⟪longitudeField (i.toTestFace.map q),D (1,0)⟫) = _
    rw [pull,pull,mul_one,mul_zero,sub_zero]
    rfl
  rw [trace,integral_const_mul]
  have int := cell_integrable cf
  rw [cellMeasure] at int ⊢
  rw [integral_prod_symm _ int]
  have fixed (t : ℝ) : (∫ x in Ioc (0:ℝ) (2*π), f (x,t)) = poloidalPeriod B i.R i.z φ := by
    rw [← intervalIntegral.integral_of_le two_pi_pos.le]
    exact period i cb z t φ
  simp only [fixed]
  rw [← intervalIntegral.integral_of_le two_pi_pos.le,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_left_comm]
  rfl

end Meridian

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
