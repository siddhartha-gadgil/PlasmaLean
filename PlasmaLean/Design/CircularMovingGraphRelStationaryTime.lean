/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryMoving

/-! # Differentiating the law against time-dependent tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

variable {ρ : ℝ → Measure Space} {Q : (Space → ℝ) → ℝ → ℝ}
    {m t : ℝ} {F G : ℝ → Space → ℝ}

/-- Average the time derivative along the segment from one time to another. -/
def segmentTest (G : ℝ → Space → ℝ) (t s : ℝ) (p : Space) :=
  ∫ r in (0:ℝ)..1, G ((s-t)*r + t) p

/-- The averaged test is jointly continuous, including the diagonal. -/
theorem segment_continuous (cg : Continuous (Function.uncurry G)) (t : ℝ) :
    Continuous (Function.uncurry (segmentTest G t)) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x : ℝ × Space => fun r => G ((x.1-t)*r + t) x.2) ?_ 0 1
  exact cg.comp (show Continuous (fun x : (ℝ × Space) × ℝ =>
    ((x.1.1 - t) * x.2 + t, x.1.2)) by fun_prop)

/-- Integral remainder formula for the first variation of a test. -/
theorem time_expansion (cg : Continuous (Function.uncurry G))
    (d : ∀ s p, HasDerivAt (fun r => F r p) (G s p) s) (t s : ℝ) (p : Space) :
    F s p = F t p + (s-t) * segmentTest G t s p := by
  have ig : IntervalIntegrable (fun r => G r p) volume t s :=
    (cg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t s
  have e := intervalIntegral.smul_integral_comp_mul_add
    (a := (0:ℝ)) (b := 1) (fun r => G r p) (s-t) t
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at e
  rw [segmentTest,e,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => d r p) ig]
  ring

/-- Variation of a factor which vanishes at the base point only needs
continuity of its other factor. -/
theorem derivative_vanishing_factor {a : ℝ → ℝ} (h : ContinuousAt a t) :
    HasDerivAt (fun s => (s-t) * a s) (a t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  simp only [sub_self,zero_mul,sub_zero]
  exact (mul_div_cancel_left₀ (a s) (sub_ne_zero.mpr hs)).symm

/-- Leibniz rule for the evolving law and a moving test. Weak continuity
of the law suffices to pass to the limit in the averaged derivative. -/
theorem SpeciesEquation.moving_derivative (e : SpeciesEquation ρ m Q)
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (d : ∀ s p, HasDerivAt (fun r => F r p) (G s p) s) (ht : t ∈ Ioo (0:ℝ) 10) :
    HasDerivAt (fun s => ∫ p, F s p ∂ρ s)
      (Q (F t) t + ∫ p, G t p ∂ρ t) t := by
  have n := Icc_mem_nhds ht.1 ht.2
  have c := segment_continuous cg t
  have l := (e.moving _ c).continuousAt n
  have v := derivative_vanishing_factor l
  have eq : segmentTest G t t = G t := by
    ext p
    simp [segmentTest]
  rw [eq] at v
  have a := (e.evolution (F t) (test_slice cf t)).derivative ht
  refine (a.fun_add v).congr_of_eventuallyEq ?_
  filter_upwards [n] with s hs
  have r := e.rotation s hs
  have := r.finite
  have i := ball_integrable r.supp (test_slice cf t)
  have j := (ball_integrable r.supp (test_slice c s)).const_mul (s-t)
  rw [← integral_const_mul, ← integral_add i j]
  exact integral_congr_ae (ae_of_all _ fun p => time_expansion cg d t s p)

/-- Full homogeneous equation on every pulse prefix for a time-dependent
momentum test. The time derivative, magnetic force and angular scattering
are integrated together under the current law. -/
theorem SpeciesEquation.weak_time (e : SpeciesEquation ρ m Q)
    (src : Moving Q) (q : ℝ) (B : ℝ → Space) {ν : ℝ → Space → ℝ}
    (r : ∀ t ∈ Icc (0:ℝ) 10, AngularRate (ν t))
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (d : ∀ s p, HasDerivAt (fun r => F r p) (G s p) s)
    (c : ∀ s ∈ Icc (0:ℝ) 10, ContDiff ℝ 2 (F s)) :
    PrefixEquation (fun t => ∫ p, F t p ∂ρ t)
      (fun t => Q (F t) t +
        ∫ p, G t p + rotationTest m q (B t) (ν t) (F t) p ∂ρ t) := by
  have e' : PrefixEquation (fun t => ∫ p, F t p ∂ρ t)
      (fun t => Q (F t) t + ∫ p, G t p ∂ρ t) :=
    PrefixEquation.of_deriv (e.moving _ cf) ((src _ cf).add (e.moving _ cg))
      (fun _ h => e.moving_derivative cf cg d h)
  refine e'.congr (fun _ _ => rfl) ?_
  intro t ht
  have l := e.rotation t ht
  have := l.finite
  obtain ⟨i,z⟩ := l.combined q (B t) (r t ht) (c t ht)
  dsimp only
  rw [integral_add (ball_integrable l.supp (test_slice cg t)) i,z,add_zero]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
