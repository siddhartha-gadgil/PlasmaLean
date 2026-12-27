/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalCurl

/-! # Exact magnetic energy excess for compact curl perturbations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.LocalEnergy

open Fields.QSRank AmbientShift
open scoped RealInnerProductSpace

variable {U : Set Space} {A B : Space → Space}

theorem compact_cross {n : WithTop ℕ∞} (ca : ContDiff ℝ n A) (k : HasCompactSupport A)
    (sub : tsupport A ⊆ U) (op : IsOpen U) (cb : ContDiffOn ℝ n B U) :
    ContDiff ℝ n (fun x => cross (A x) (B x)) ∧
    HasCompactSupport (fun x => cross (A x) (B x)) := by
  have zv (x) (hx : x ∉ tsupport A) : cross (A x) (B x) = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hx,cross_zero_left'']
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hasCompactSupport_of_vanish k.isCompact zv⟩
  intro x
  by_cases hx : x ∈ U
  · exact (crossBilinear.contDiff.comp ca).contDiffAt.clm_apply (cb.contDiffAt (op.mem_nhds hx))
  apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds (mt (@sub x) hx)] with y hy
  exact zv y hy

theorem cross_vacuum (ca : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (sub : tsupport A ⊆ U) (vac : VacuumField U B) :
    Integrable (fun x => ⟪fieldCurl A x,B x⟫) ∧ (∫ x, ⟪fieldCurl A x,B x⟫) = 0 := by
  let Y := fun y => cross (A y) (B y)
  obtain ⟨cy,ky⟩ := compact_cross ca k sub vac.isOpen
    (vac.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have eq : (fun x => ⟪fieldCurl A x,B x⟫) = fieldDiv Y := by
    funext x
    by_cases hx : x ∈ U
    · have b := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hx)).differentiableAt
        (by norm_num)
      have h := crossBilinear.hasFDerivAt_of_bilinear
        (ca.differentiable one_ne_zero x).hasFDerivAt b.hasFDerivAt
      have e : fieldDiv Y x = ⟪fieldCurl A x,B x⟫ - ⟪fieldCurl B x,A x⟫ := by
        change fieldDiv (fun y => crossBilinear (A y) (B y)) x = _
        rw [fieldDiv,h.fderiv]
        simp [divOp,fieldCurl,curlOp,PiLp.inner_apply,Fin.sum_univ_three,crossBilinear_apply,
          cross,crossProduct]
        ring
      rw [e,vac.curl_eq_zero x hx,inner_zero_left,sub_zero]
    · have nx := mt (@sub x) hx
      rw [fieldDiv_vanish (isClosed_tsupport A) (Y := Y)
        (fun y hy => by simp [Y,image_eq_zero_of_notMem_tsupport hy,cross_zero_left'']) x nx]
      have e := (notMem_tsupport_iff_eventuallyEq.mp nx).fderiv_eq (𝕜 := ℝ)
      simp [fieldCurl,e,curlOp,PiLp.inner_apply,Fin.sum_univ_three]
  rw [eq]
  exact ⟨(continuous_fieldDiv cy).integrable_of_hasCompactSupport (div_support ky),
    integral_fieldDiv_eq_zero cy ky⟩

/-- Exact energy difference on a fixed region for arbitrary finite curl perturbations.
The background field need not have finite energy on all of space. -/
theorem magnetic_excess (ca : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (sub : tsupport A ⊆ U) (vac : VacuumField U B) :
    (∫ x, ‖B x + fieldCurl A x‖ ^ 2 - ‖B x‖ ^ 2) = ∫ x, ‖fieldCurl A x‖ ^ 2 := by
  have c : Continuous (fieldCurl A) := by
    have d := ca.continuous_fderiv one_ne_zero
    unfold fieldCurl curlOp
    fun_prop
  have m : Integrable (fun x => ‖fieldCurl A x‖ ^ 2) := by
    apply (c.norm.pow 2).integrable_of_hasCompactSupport
    apply hasCompactSupport_of_vanish k.isCompact
    intro x hx
    have e := (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)
    simp [fieldCurl,e,curlOp]
  obtain ⟨i,z⟩ := cross_vacuum ca k sub vac
  have e (x) : ‖B x + fieldCurl A x‖ ^ 2 - ‖B x‖ ^ 2 =
      2 * ⟪fieldCurl A x,B x⟫ + ‖fieldCurl A x‖ ^ 2 := by
    rw [norm_add_sq_real,real_inner_comm]
    ring
  simp_rw [e]
  rw [integral_add (i.const_mul 2) m,integral_const_mul,z,mul_zero,zero_add]

end Persist.LocalEnergy
end PlasmaLean.Circular.Construction.Flow
