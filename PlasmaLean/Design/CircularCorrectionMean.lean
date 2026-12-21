/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionHit

/-! # Graph intersection controls a vertical mean left by the correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem absorb_mean {P : Plane → Plane} (hit : MeetsGraphs 1 5 P)
    (H : ℝ ≃ₜ ℝ) (I : ℝ → ℝ) (ci : Continuous I)
    (deg : ∀ t, H (t+2*π) = H t+2*π) (per : Function.Periodic I (2*π))
    (hi : ∀ t, I t ∈ Icc 1 5)
    {Ω L ε b K : ℝ} (pb : 0 < b) (pl : 0 ≤ L) (pk : 0 ≤ K)
    (lip : ∀ x y, |I x - I y| ≤ L * |H x - H y|)
    (R N : ℂ → Angles) (m : ℂ)
    (real : ∀ t : ℝ, R t = embedPoint (P (H t,I t)) - embedPoint (H (t+Ω), I (t+Ω)))
    (vert : ∀ t : ℝ, (N t).1 = 0)
    (ratio : ∀ t : ℝ, ∀ z : ℂ, |z.im| < b → ‖N z‖ ≤ K * ‖N t‖)
    (small : ∀ z : ℂ, |z.im| < b → ‖R z - m • N z‖ ≤ ε) :
    ∀ z : ℂ, |z.im| < b → ‖R z‖ ≤ (1 + K*(1+L))*ε := by
  obtain ⟨t,u,eq⟩ := graph_hit hit H I ci deg per hi
  have err := small t (by simpa)
  rw [real,eq] at err
  have ang : |H u - H (t+Ω)| ≤ ε := by
    simpa [embedPoint,vert,← Complex.ofReal_sub] using (norm_fst_le _).trans err
  have act : ‖((I u : ℂ) - I (t+Ω)) - m*(N t).2‖ ≤ ε :=
    (norm_snd_le _).trans err
  have y : ‖(I u : ℂ) - I (t+Ω)‖ ≤ L * ε := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (lip u _).trans (mul_le_mul_of_nonneg_left ang pl)
  have ep := (norm_nonneg _).trans err
  have bd : ‖m • N t‖ ≤ (1+L)*ε := by
    rw [Prod.norm_def]
    apply max_le
    · simp only [Prod.smul_fst,vert,smul_zero,norm_zero]
      positivity
    · change ‖m*(N t).2‖ ≤ _
      rw [← sub_sub_cancel ((I u : ℂ) - I (t+Ω)) (m*(N t).2)]
      exact (norm_sub_le _ _).trans (by linarith)
  intro z hz
  have mN : ‖m • N z‖ ≤ K * ((1+L)*ε) := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (ratio t z hz) (norm_nonneg m)).trans ?_
    rw [mul_left_comm,← norm_smul]
    exact mul_le_mul_of_nonneg_left bd pk
  exact (norm_le_norm_sub_add (R z) (m • N z)).trans (by linarith [small z hz])

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
