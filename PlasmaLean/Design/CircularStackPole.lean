/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalPair

/-! # Differentiation of the boundary representation in the source position -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem cell_deriv {f g : ℝ → AnglePoint → ℝ}
    (cf : ∀ᶠ t in 𝓝 (0:ℝ), Continuous (f t))
    (der : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q, HasDerivAt (fun s => f s q) (g t q) t)
    (reg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q, ContinuousAt (Function.uncurry g) (t,q)) :
    HasDerivAt (fun t => cell (f t)) (cell (g 0)) 0 := by
  obtain ⟨r,pr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (der.and reg)
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have ck : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have c : ContinuousOn (Function.uncurry g) (Metric.closedBall 0 r ×ˢ K) := by
    rintro ⟨t,q⟩ h
    exact ((sub h.1).2 q).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod ck).exists_bound_of_continuousOn c
  have ev : ∀ᵐ q ∂cellMeasure, q ∈ K := by
    rw [cellMeasure,Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
      (fun _ h => prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self h)
  have c0 : Continuous (g 0) := continuous_iff_continuousAt.mpr (fun q =>
    (reg.self_of_nhds q).comp (continuousAt_const.prodMk_nhds continuousAt_id))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := cellMeasure)
    (F := f) (F' := g) (Metric.closedBall_mem_nhds _ pr)
    (cf.mono fun _ h => h.aestronglyMeasurable) (cell_integrable cf.self_of_nhds)
    c0.aestronglyMeasurable (ev.mono fun q hq t ht => hC (t,q) ⟨ht,hq⟩)
    (integrable_const C) (Eventually.of_forall fun q t ht => (sub ht).1 q)).2
  rw [cell_eq c0]
  exact h.congr_of_eventuallyEq (cf.mono fun _ h => cell_eq h)

def poleDirection (μ : ℝ) (u v : Space) := (-μ/4) • cross u v

def poleLine (μ : ℝ) (y u v : Space) (t : ℝ) := y + t • poleDirection μ u v

theorem pole_deriv (μ : ℝ) (y u v : Space) (t : ℝ) :
    HasDerivAt (poleLine μ y u v) (poleDirection μ u v) t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (poleDirection μ u v)).const_add y)

theorem pole_scalar (μ : ℝ) (y u v x : Space) {t : ℝ} (h : x ≠ poleLine μ y u v t) :
    HasDerivAt (fun s => 1 / ‖x-poleLine μ y u v s‖)
      (dipolePotential μ (poleLine μ y u v t) u v x) t := by
  let r := x-poleLine μ y u v t
  have hr : r ≠ 0 := sub_ne_zero.mpr h
  have hn := norm_ne_zero_iff.mpr hr
  have d := (hasDerivAt_inv hn).comp_hasFDerivAt r (norm_differentiable hr).hasFDerivAt
  have e := d.comp_hasDerivAt t ((pole_deriv μ y u v t).const_sub x)
  convert e using 1
  · ext s; simp only [Function.comp_apply,one_div]
  · change _ = (-(‖r‖ ^ 2)⁻¹) • fderiv ℝ (fun z : Space => ‖z‖) r (-poleDirection μ u v)
    rw [smul_eq_mul,fderiv_norm_apply hr]
    change (-μ/4) * inner ℝ (inverseCube r) (cross u v) = _
    rw [inverseCube,real_inner_smul_left,inner_neg_right,poleDirection,real_inner_smul_right]
    field_simp

theorem pole_vector (μ : ℝ) (y u v x : Space) {t : ℝ} (h : x ≠ poleLine μ y u v t) :
    HasDerivAt (fun s => -inverseCube (x-poleLine μ y u v s))
      (dipole μ (poleLine μ y u v t) u v x) t := by
  have d := (inverseCube_contDiffOn.contDiffAt
    (isOpen_ne.mem_nhds (sub_ne_zero.mpr h))).differentiableAt (by simp)
  have e := (d.hasFDerivAt.comp_hasDerivAt t ((pole_deriv μ y u v t).const_sub x)).neg
  rw [dipole_value μ _ u v h]
  simpa only [poleDirection,map_neg,map_smul,neg_neg] using! e

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
