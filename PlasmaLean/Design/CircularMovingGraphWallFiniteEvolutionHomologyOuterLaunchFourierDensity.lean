/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierOrbit

/-! # Recovery of the pressure density from its signed Fourier coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




namespace FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : (Plane → ℝ) → ℝ}

theorem decay (a : SmoothOrbit M L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, |L (probe k)| * R k 0 ^ 11 ≤ B := by
  obtain ⟨C,c,b⟩ := test_bound a
  obtain ⟨X,hx,dx⟩ := probe_orbit a (1,0)
  obtain ⟨Y,hy,dy⟩ := probe_orbit a (0,1)
  let B := C * ‖signedPart‖ + X + Y
  have pb : 0 ≤ B := by unfold B; positivity
  refine ⟨3^12 * B,by positivity,fun k => ?_⟩
  have r := zero_lt_one.trans_le (one_le k 0)
  have z : min (R k 0) (R 0 0) = 1 := by
    rw [show R 0 0 = 1 by simp [R],min_eq_right (one_le k 0)]
  have h : |L (probe k)| * R k 0 ^ 12 ≤ 3^12 * B * R k 0 := by
    have d := real_translation_decay 12 k 0 (L (probe k)) (B := B * R k 0)
    rw [z,mul_one,mul_one,← mul_assoc] at d
    apply d
    · have u := b _ (probe_smooth k) (probe_periodic k) _ (mul_nonneg (norm_nonneg _) r.le)
        (probe_bound k)
      rw [Real.norm_eq_abs,← mul_assoc] at u
      exact u.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith) r.le)
    · rw [norm_iterated_translate]
      simpa [angularRate] using (dx k).trans
        (mul_le_mul_of_nonneg_right (show X ≤ B by unfold B; linarith [mul_nonneg c (norm_nonneg signedPart)]) r.le)
    · rw [norm_iterated_translate]
      simpa [angularRate] using (dy k).trans
        (mul_le_mul_of_nonneg_right (show Y ≤ B by unfold B; linarith [mul_nonneg c (norm_nonneg signedPart)]) r.le)
  apply le_of_mul_le_mul_right _ r
  rw [mul_assoc,← pow_succ]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le k 0) (by norm_num : 11+1 ≤ 12))
    (abs_nonneg _)).trans h

theorem summable (a : SmoothOrbit M L) :
    Summable (fun k => (R k 0 ^ 9 * L (probe k))^2) := by
  obtain ⟨B,_,h⟩ := decay a
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (tail_summable.mul_left (B^2))
  have r := zero_lt_one.trans_le (one_le k 0)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  convert pow_le_pow_left₀ (by positivity) (h k) 2 using 1
  rw [mul_pow,mul_pow,sq_abs]
  ring

/-- Twelfth translation derivatives compensate for the one derivative consumed
by the auxiliary estimate. The ninth weighted square sum gives a C⁵ density. -/
theorem density (a : SmoothOrbit M L) :
    ∃ f : Plane → ℝ, ContDiff ℝ 5 f ∧ Periodic f ∧ ∀ k, realLoad f k = L (probe k) := by
  let y := fun k => R k 0 ^ 9 * L (probe k)
  have m : Memℓp y 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    have hsm : Summable (fun k => (y k)^2) := summable a
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hsm
  let x : ScalarModes := ((2*π)^2)⁻¹ • (⟨y,m⟩ : ScalarModes)
  refine ⟨synthesis 9 x,synthesis_smooth (m:=5) (by norm_num) _,synthesis_periodic _,fun k => ?_⟩
  rw [realLoad_synthesis (by norm_num)]
  change (2*π)^2 * (((2*π)^2)⁻¹ * (R k 0 ^ 9 * L (probe k)) / R k 0 ^ 9) = _
  have pos := zero_lt_one.trans_le (one_le k 0)
  field_simp

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
