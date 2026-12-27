/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineShift

/-! # Physical-space representation of the cosine multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel

variable {W : State} {A : Space → Fiber}

theorem waveShift_integrable (U : State) (c : ContDiff ℝ 1 A)
    (k : HasCompactSupport A) (s : ℝ) :
    Integrable (wavePair U (waveShift A s)) (sphereLaw.prod volume) := by
  obtain ⟨_,i,d⟩ := wavePair_majorant U c k s
  exact i.mono' (wavePair_meas U (waveShift_cont c s))
    (ae_of_all _ fun p => (d p s (mem_ball_self one_pos)).1)

theorem waveDiff_integrable (U : State) (c : ContDiff ℝ 1 A)
    (k : HasCompactSupport A) (s : ℝ) :
    Integrable (wavePair U (waveDiff A s)) (sphereLaw.prod volume) := by
  obtain ⟨_,i,d⟩ := wavePair_majorant U c k s
  exact i.mono' (wavePair_meas U (waveDiff_cont c s))
    (ae_of_all _ fun p => (d p s (mem_ball_self one_pos)).2)

theorem waveShift_pair (U : State) (w : ∀ᵐ x, W x = A x)
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) (s : ℝ) :
    (1 / (4 * π : ℂ)) * (∫ p, wavePair U (waveShift A s) p ∂sphereLaw.prod volume) =
      (s:ℂ) / (4 * π) * ∫ ω : Ray, inner ℂ U (moved (s • (ω:Space)) W) ∂sphereLaw := by
  rw [integral_prod _ (waveShift_integrable U c k s),
    show (s:ℂ) / (4 * π) = (1 / (4 * π:ℂ)) * s by ring,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [moved_ae (s • (ω:Space)) W,
    (measurePreserving_sub_right volume (s • (ω:Space))).quasiMeasurePreserving.ae w]
    with x h g
  simp only [wavePair,waveShift,h,g,← Complex.coe_smul,inner_smul_right]

/-- Kirchhoff's cosine formula paired with arbitrary finite-energy data. -/
theorem cosine_shift (U : State) (w : ∀ᵐ x, W x = A x)
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) (t : ℝ) :
    (∫ ξ, (Real.cos (freq ξ * t):ℂ) * inner ℂ (fourier U ξ) (fourier W ξ)) =
      (1/(4*π:ℂ)) * ∫ ω : Ray, (∫ x, inner ℂ (U x)
        (A (x - t • (ω:Space)) - t • fderiv ℝ A (x - t • (ω:Space)) (ω:Space))) ∂sphereLaw := by
  obtain ⟨b,i,d⟩ := wavePair_majorant U c k t
  obtain ⟨j,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => wavePair U (waveShift A s)) (F' := fun s => wavePair U (waveDiff A s))
    (ball_mem_nhds t one_pos) (Eventually.of_forall fun s => wavePair_meas U (waveShift_cont c s))
    (waveShift_integrable U c k t) (wavePair_meas U (waveDiff_cont c t))
    (ae_of_all _ fun p s hs => (d p s hs).2) i
    (ae_of_all _ fun p s _ => wavePair_derivative U c s p)
  have a := h.const_mul (1/(4*π:ℂ))
  rw [funext (waveShift_pair U w c k),integral_prod _ j] at a
  exact (cosine_pairing U W t).unique a

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
