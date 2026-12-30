/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonModes

/-! # The constant mode needs only one point of intersection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

def Crossing (R : ℂ → Angles) (L : ℝ) : Prop :=
  ∃ t : ℝ, ‖(R t).2‖ ≤ L * ‖(R t).1‖

theorem Crossing.absorb {R : ℂ → Angles} {L ε b K Ω : ℝ}
    {A : ℂ → Angles →L[ℂ] Angles} (hit : Crossing R L) (v : Vertical A b K)
    (pb : 0 < b) (pl : 0 ≤ L) (pk : 0 ≤ K) (m : ℂ)
    (small : ∀ z : ℂ, |z.im| < b → ‖R z - m • A (z+Ω) (0,1)‖ ≤ ε) :
    ∀ z : ℂ, |z.im| < b → ‖R z‖ ≤ (1 + K*(1+L))*ε := by
  obtain ⟨t,lip⟩ := hit
  let N := fun z : ℂ => A (z+Ω) (0,1)
  have vert : (N t).1 = 0 := by simpa [N] using v.real (t+Ω)
  have err : ‖R t - m • N t‖ ≤ ε := small t (by simpa)
  have ang : ‖(R t).1‖ ≤ ε := by simpa [vert] using (norm_fst_le _).trans err
  have act : ‖(R t).2 - m*(N t).2‖ ≤ ε := (norm_snd_le _).trans err
  have y := lip.trans (mul_le_mul_of_nonneg_left ang pl)
  have ep := (norm_nonneg _).trans err
  have bd : ‖m • N t‖ ≤ (1+L)*ε := by
    rw [Prod.norm_def]
    apply max_le
    · simp only [Prod.smul_fst,vert,smul_zero,norm_zero]
      positivity
    · change ‖m*(N t).2‖ ≤ _
      rw [← sub_sub_cancel (R t).2 (m*(N t).2)]
      exact (norm_sub_le _ _).trans (by linarith)
  intro z hz
  have ratio : ‖N z‖ ≤ K * ‖N t‖ := by
    simpa [N] using v.ratio (t+Ω) (z+Ω) (by simpa using hz)
  have mN : ‖m • N z‖ ≤ K * ((1+L)*ε) := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ratio (norm_nonneg m)).trans ?_
    rw [mul_left_comm,← norm_smul]
    exact mul_le_mul_of_nonneg_left bd pk
  have hz' : ‖R z - m • N z‖ ≤ ε := small z hz
  exact (norm_le_norm_sub_add (R z) (m • N z)).trans (by linarith)


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
