/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupMask
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real

def ballEnergy (a : Space) (R : ℝ) (u : State) := ∫ x in ball a R, ‖u x‖ ^ 2

theorem mask_limit (a : Space) (R t : ℝ) (u : State) :
    Tendsto (fun ε => localEnergy (mask a R ε t) u) (𝓝[>] 0)
      (𝓝 (ballEnergy a (R-t) u)) := by
  let f (ε : ℝ) (x : Space) := mask a R ε t x * ‖u x‖ ^ 2
  have z : ∀ᶠ ε in 𝓝[>] (0:ℝ), localEnergy (mask a R ε t) u = ∫ x, f ε x := by
    filter_upwards [self_mem_nhdsWithin] with ε p
    obtain ⟨K,h⟩ := mask_weight a R (show 0 < ε from p)
    rw [localEnergy,L2.inner_def,← RCLike.re_to_complex,← integral_re (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [cut_ae (h.smooth t).continuous (h.compact t) u] with x j
    rw [j,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,RCLike.re_to_complex,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      ← RCLike.re_to_complex,inner_self_eq_norm_sq]
  refine Tendsto.congr' (f₁ := fun ε => ∫ x, f ε x) (z.mono fun _ e => e.symm) ?_
  rw [ballEnergy,← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (sq_int u) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε p
    obtain ⟨K,h⟩ := mask_weight a R (show 0 < ε from p)
    exact (h.smooth t).continuous.aestronglyMeasurable.mul (sq_int u).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with x
    unfold f mask
    rw [Real.norm_of_nonneg (mul_nonneg
      (smoothTransition.nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (smoothTransition.le_one _)
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  by_cases b : x ∈ ball a (R-t)
  · have e := mem_ball.mp b
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (gt_mem_nhds (show 0 < (R-t-dist x a)/2 by linarith))] with ε p q
    have i : 0 < ε := p
    have j : ε < (R-t-dist x a)/2 := q
    have m : 1 ≤ front a R ε t x := (le_div_iff₀ i).mpr (by linarith [radius_hi a i x])
    rw [indicator_of_mem b]
    simp [f,mask,smoothTransition.one_of_one_le m]
  filter_upwards [self_mem_nhdsWithin] with ε p
  have m : front a R ε t x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((le_of_not_gt (mt mem_ball.mpr b)).trans (radius_lo _ _ _))) (le_of_lt p)
  rw [indicator_of_notMem b]
  simp [f,mask,smoothTransition.zero_of_nonpos m]

theorem finite_speed (u : State) (a : Space) (R : ℝ) {s t : ℝ} (h : s ≤ t) :
    ballEnergy a (R-t) (free t u) ≤ ballEnergy a (R-s) (free s u) := by
  refine le_of_tendsto_of_tendsto (mask_limit a R t _) (mask_limit a R s _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε p
  obtain ⟨K,hK⟩ := mask_weight a R (show 0 < ε from p)
  exact hK.monotone_energy u h

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
