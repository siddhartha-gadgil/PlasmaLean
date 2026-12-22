/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathEnergy

/-! # Weak transport along compactly supported paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem weak_transport {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] [T2Space E]
    {K : Set E} {ν : Measure E} [IsFiniteMeasure ν]
    {F G : ℝ → E → ℝ} (cp : IsCompact K) (supp : ∀ᵐ x ∂ν, x ∈ K)
    (cg : ContinuousOn (Function.uncurry G) (Icc (0:ℝ) 1 ×ˢ K))
    (df : ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => F s x) (G t x) t)
    (zero : ∀ t ∈ Icc (0:ℝ) 1, (∫ x, G t x ∂ν) = 0) (i : Integrable (F 0) ν) :
    Integrable (F 1) ν ∧ (∫ x, F 1 x ∂ν) = ∫ x, F 0 x ∂ν := by
  have ig : Integrable (Function.uncurry G) ((volume.restrict (Icc (0:ℝ) 1)).prod ν) := by
    have h := cg.integrableOn_compact (μ := volume.prod ν) (isCompact_Icc.prod cp)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem supp] at h
  have diff : (fun x => ∫ t in Icc (0:ℝ) 1, G t x) =ᵐ[ν] (F 1 - F 0) := by
    filter_upwards [supp] with x hx
    have c : ContinuousOn (fun t => G t x) (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact cg.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hx⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F t x)
      (by rw [uIcc_of_le zero_le_one]; exact df x hx) c.intervalIntegrable
  have idiff : Integrable (F 1 - F 0) ν := ig.integral_prod_right.congr diff
  have i1 : Integrable (F 1) ν := by simpa using idiff.add i
  refine ⟨i1,sub_eq_zero.mp ?_⟩
  rw [← integral_sub i1 i]
  change (∫ x, (F 1 - F 0) x ∂ν) = 0
  rw [← integral_congr_ae diff, ← integral_integral_swap ig,
    setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ)) zero, integral_zero]

end PlasmaLean.Circular.Construction.Flow.Persist
