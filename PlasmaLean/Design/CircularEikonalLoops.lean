/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureLaw
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Circulations of Lipschitz lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open scoped NNReal

variable {C : ℝ≥0} {H : ℝ × ℝ → ℝ} {m : ℝ}

theorem lift_integrals (h : LipschitzWith C H)
    (px : ∀ x t, H (x+2*π,t) = H (x,t)) (pt : ∀ x t, H (x,t+2*π) = H (x,t)+m) :
    (∀ t, (∫ x in -π..π, deriv (fun u => H (u,t)) x) = 0) ∧
    (∀ x, (∫ t in -π..π, deriv (fun u => H (x,u)) t) = m) := by
  have e : -π + 2*π = π := by ring
  constructor
  · intro t
    have ac : AbsolutelyContinuousOnInterval (fun u => H (u,t)) (-π) π :=
      (h.comp (LipschitzWith.prodMk_right t)).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [ac.integral_deriv_eq_sub,sub_eq_zero]
    simpa only [e] using px (-π) t
  intro x
  have ac : AbsolutelyContinuousOnInterval (fun u => H (x,u)) (-π) π :=
    (h.comp (LipschitzWith.prodMk_left x)).lipschitzOnWith.absolutelyContinuousOnInterval
  rw [ac.integral_deriv_eq_sub,sub_eq_iff_eq_add',← pt,e]

theorem lift_integrals_ae (h : LipschitzWith C H)
    (px : ∀ x t, H (x+2*π,t) = H (x,t)) (pt : ∀ x t, H (x,t+2*π) = H (x,t)+m) :
    (∀ᵐ t : ℝ, (∫ x in -π..π, fderiv ℝ H (x,t) (1,0)) = 0) ∧
    (∀ᵐ x : ℝ, (∫ t in -π..π, fderiv ℝ H (x,t) (0,1)) = m) := by
  obtain ⟨i,j⟩ := lift_integrals h px pt
  have hd : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, DifferentiableAt ℝ H q :=
    h.ae_differentiableAt
  have hs : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, DifferentiableAt ℝ H q.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd
  constructor
  · filter_upwards [Measure.ae_ae_of_ae_prod hs] with t ht
    refine Eq.trans (intervalIntegral.integral_congr_ae ?_) (i t)
    filter_upwards [ht] with x hx
    intro _
    have d : HasDerivAt (fun u => (u,t)) (1,0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    exact (hx.hasFDerivAt.comp_hasDerivAt x d).deriv.symm
  filter_upwards [Measure.ae_ae_of_ae_prod hd] with x hx
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) (j x)
  filter_upwards [hx] with t ht
  intro _
  have d : HasDerivAt (fun u => (x,u)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (ht.hasFDerivAt.comp_hasDerivAt t d).deriv.symm

end PlasmaLean.Circular.Construction.Flow
