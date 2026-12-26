/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackMeridianOrientation

/-! # Vanishing meridional period of a vacuum field on the solid core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical
open CurvedFace Design.RationalStellarator

private theorem cross_inner (b ξ u w : Space) :
    ⟪cross b ξ, cross u w⟫ = ⟪b, u⟫ * ⟪ξ, w⟫ - ⟪b, w⟫ * ⟪ξ, u⟫ := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

variable (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) (pos : ∀ x y, 0 < i.R x y)
    (dom : closure (core i.R i.z) ⊆ domain)
    {Ω : Set Space} {B : Space → Space} (vac : VacuumField Ω B)
    (sub : closure (core i.R i.z) ⊆ Ω)

include out axis cp pos dom vac sub in
theorem core_meridian : Stress.ZeroPeriod i.toTestFace.map B := by
  have mem (q) : i.toTestFace.map q ∈ Ω := by
    apply sub
    rw [i.closure_core_eq out]
    exact Or.inr (mem_range_self _)
  let f := fun q => torusForm B i.R i.z q (1,0)
  have cf : Continuous f := (i.periodic_c2.continuous_torusForm (B := B)
    (fun q => vac.contDiffOn.continuousOn.continuousAt (vac.isOpen.mem_nhds (mem q)))).clm_apply
      continuous_const
  obtain ⟨σ,ns,orient⟩ := normal_orientation i
  have trace : flux i (fun x => cross (B x) (longitudeField x)) = fun q => σ * f q := by
    funext q
    let D := fderiv ℝ i.toTestFace.map q
    have pull (v) : ⟪longitudeField (i.toTestFace.map q),D v⟫ = v.2 :=
      DFunLike.congr_fun (i.longitude_pull pos q) v
    unfold flux
    rw [← real_inner_smul_right,orient,real_inner_smul_right,cross_inner]
    change σ * (⟪B (i.toTestFace.map q), D (1,0)⟫ * ⟪longitudeField (i.toTestFace.map q),D (0,1)⟫ -
      ⟪B (i.toTestFace.map q),D (0,1)⟫ * ⟪longitudeField (i.toTestFace.map q),D (1,0)⟫) = _
    rw [pull,pull,mul_one,mul_zero,sub_zero]
    rfl
  have z := longitude_integral i out axis cp dom vac sub
  rw [trace,integral_const_mul,mul_eq_zero] at z
  have avg := z.resolve_left ns
  have int := cell_integrable cf
  rw [cellMeasure] at avg int
  rw [integral_prod_symm _ int] at avg
  intro φ
  have fixed (t : ℝ) : (∫ x in Ioc (0:ℝ) (2*π), f (x,t)) = poloidalPeriod B i.R i.z φ := by
    rw [← intervalIntegral.integral_of_le two_pi_pos.le]
    exact i.periodic_c2.poloidalPeriod_eq_of_curl_eq_zero vac.isOpen
      (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem t φ
  simp only [fixed] at avg
  rw [← intervalIntegral.integral_of_le two_pi_pos.le,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at avg
  exact (mul_eq_zero.mp avg).resolve_left two_pi_pos.ne'

include out axis cp pos dom vac sub in
theorem core_poloidal : poloidalPeriod B i.R i.z 0 = 0 :=
  core_meridian i out axis cp pos dom vac sub 0

end PlasmaLean.Circular.CoilControl.SmoothBoundary
