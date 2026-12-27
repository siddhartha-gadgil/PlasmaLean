/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierSpace

/-! # Integrated mass of a decreasing smooth time window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T : ℝ} {ψ f : ℝ → ℝ}

theorem Terminal.slope (a : Terminal T ψ) (p : 0 ≤ T) :
    IntegrableOn (fun t => -deriv ψ t) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, -deriv ψ t) ≤ 1 := by
  have c := a.smooth.continuous_deriv (by simp)
  have j := c.intervalIntegrable (μ:=volume) 0 T
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp j.neg,?_⟩
  rw [integral_neg,← intervalIntegral.integral_of_le p,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => a.smooth.differentiable (by simp) t)
      j,a.stop,zero_sub,neg_neg]
  exact (a.range 0 ⟨le_rfl,p⟩).2

theorem time_mul {g : ℝ → ℝ} (h : Continuous g)
    (i : Integrable f (volume.restrict (Ioc 0 T))) :
    Integrable (fun t => g t * f t) (volume.restrict (Ioc 0 T)) :=
  IntegrableOn.continuousOn_mul_of_subset h.continuousOn i
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self

theorem time_bound {w a q s j : ℝ → ℝ} {H N O B Λ : ℝ}
    (p : 0 ≤ T) (m : Terminal T ψ) (o : 0 ≤ O)
    (fi : Integrable f (volume.restrict (Ioc 0 T)))
    (wi : Integrable w (volume.restrict (Ioc 0 T)))
    (ai : Integrable a (volume.restrict (Ioc 0 T)))
    (qi : Integrable q (volume.restrict (Ioc 0 T)))
    (si : Integrable s (volume.restrict (Ioc 0 T)))
    (ji : Integrable j (volume.restrict (Ioc 0 T)))
    (z : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      f t + H * w t + (3/4) * ((-deriv ψ t) * a t) ≤
        (-deriv ψ t) * O + N*B*Λ + N*B*(ψ t * a t) + 2*(ψ t * q t) +
        N * s t + (2 + 2 * |H|) * j t) :
    (∫ t in Ioc 0 T, f t) + H * (∫ t in Ioc 0 T, w t) +
        (3/4) * (∫ t in Ioc 0 T, (-deriv ψ t) * a t) ≤
      O + T*(N*B*Λ) + N*B*(∫ t in Ioc 0 T, ψ t * a t) +
        2*(∫ t in Ioc 0 T, ψ t * q t) + N * (∫ t in Ioc 0 T, s t) +
        (2 + 2 * |H|) * (∫ t in Ioc 0 T, j t) := by
  obtain ⟨mi,mh⟩ := m.slope p
  have ci : Integrable (fun _ => N*B*Λ) (volume.restrict (Ioc 0 T)) := integrable_const _
  have x := fi.add (wi.const_mul H)
  have k := (time_mul (m.smooth.continuous_deriv (by simp)).neg ai).const_mul (3/4)
  have e := (Integrable.mul_const mi O).add ci
  have r := (time_mul m.smooth.continuous ai).const_mul (N*B)
  have v := (time_mul m.smooth.continuous qi).const_mul 2
  have u := (e.add r).add v
  have l := u.add (si.const_mul N)
  have i := integral_mono_ae (x.add k) (l.add (ji.const_mul (2+2 * |H|))) z
  rw [integral_add' x k,integral_add' fi (wi.const_mul _),
    integral_add' l (ji.const_mul _),integral_add' u (si.const_mul _),
    integral_add' (e.add r) v,integral_add' e r,integral_add' (Integrable.mul_const mi O) ci,
    setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left p,smul_eq_mul,
    integral_mul_const] at i
  simp only [integral_const_mul,Pi.neg_apply] at i
  linarith only [i,mul_le_mul_of_nonneg_right mh o]

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
