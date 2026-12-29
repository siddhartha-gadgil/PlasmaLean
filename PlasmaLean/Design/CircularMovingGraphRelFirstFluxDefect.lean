/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCancellation

/-! # Estimating transport by a single frozen velocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}

theorem shift_gradient_norm (c : ContDiff ℝ ∞ g) :
    (∫ x, ‖fderiv ℝ (shift g T v s) x‖) = ∫ x, ‖fderiv ℝ g x‖ := by
  simp_rw [shift_gradient c]
  exact integral_add_right_eq_self (fun y => ‖fderiv ℝ g y‖) _

namespace Frame

variable (f : Frame W T H g v)
include f

theorem current_bound (p : Balance W H M ρ S J) (h : s ∈ Icc 0 T)
    (u : t ∈ Icc 0 H) (a : 0 ≤ K)
    (m : ∀ᵐ x ∂volume.restrict W, ‖J t x - ρ t x • v‖ ≤ K) :
    ‖testFlux (shift g T v s) J t - testMass (tangent g T v s) ρ t‖ ≤
      (∫ x, ‖fderiv ℝ g x‖) * K := by
  let l := shift g T v s
  let d := tangent g T v s
  have z := f.inside s h
  have y := (tangent_sub f.smooth).trans z
  have c : ContDiff ℝ ∞ l := shift_smooth f.smooth
  have k : HasCompactSupport l := f.compact.of_isClosed_subset (isClosed_tsupport _) z
  have i := (c.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (μ:=volume) (k.fderiv ℝ)
  have j : IntegrableOn (fun x => fderiv ℝ l x (J t x)) f.B := by
    have f₀ : Measurable (J t) := p.current.comp (measurable_const.prodMk measurable_id)
    have c₀ : Continuous (fun x : (Space →L[ℝ] ℝ) × Space => x.1 x.2) :=
      continuous_fst.clm_apply continuous_snd
    apply ((i.norm.mul_const M).integrableOn).mono'
      (c₀.measurable.comp ((c.continuous_fderiv (by simp)).measurable.prodMk
        f₀)).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae_restrict_of_subset f.sub (p.flux t u)] with x b
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  have q : IntegrableOn (fun x => d x * ρ t x) f.B :=
    ((tangent_smooth f.smooth).continuous.continuousOn.integrableOn_compact f.compact).mul_bdd
      (p.density t u).1.aestronglyMeasurable
        (ae_restrict_of_ae_restrict_of_subset f.sub (p.density t u).2)
  have e : testFlux l J t = ∫ x in f.B, fderiv ℝ l x (J t x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (mt (@z x) hx)]; rfl)).symm
  change ‖testFlux l J t - testMass d ρ t‖ ≤ _
  rw [e,local_test y,← integral_sub j q,← shift_gradient_norm (T:=T) (v:=v) (s:=s) f.smooth,
    ← integral_mul_const]
  refine le_trans (norm_integral_le_of_norm_le (i.norm.mul_const K).integrableOn ?_)
    (setIntegral_le_integral (i.norm.mul_const K)
      (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) a))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset f.sub m] with x mx
  have d₀ : d x = fderiv ℝ l x v := by unfold l; rw [shift_gradient f.smooth]; rfl
  rw [d₀,mul_comm _ (ρ t x),← smul_eq_mul,← map_smul,← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left mx (norm_nonneg _))

end Frame

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
