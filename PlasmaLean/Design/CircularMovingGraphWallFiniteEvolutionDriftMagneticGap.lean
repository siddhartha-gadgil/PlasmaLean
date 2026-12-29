/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticFace

/-! # Field separation near supporting points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

/-- Distance of a vector from the line of translation. -/
def Transverse (c b : Space) (k : ℝ) := ∀ r : ℝ, k ≤ ‖b - r • c‖

theorem Transverse.neg {b : Space} (a : Transverse (-c) b β) :
    Transverse c b β := by
  intro r
  simpa only [smul_neg,neg_smul,neg_neg] using a (-r)

theorem Transverse.stretch {b : Space} (a : Transverse c b β) (r t : ℝ) (l : t ≠ 0) :
    |t| * β ≤ ‖r • c - t • b‖ := by
  have j : t • (b - (r/t) • c) = t • b - r • c := by
    rw [smul_sub,← mul_smul,mul_div_cancel₀ _ l]
  rw [norm_sub_rev,← j,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (a _) (abs_nonneg _)

theorem transverse_close {a b : Space} (o : ⟪c,a⟫ = 0) (m : β ≤ ‖a‖)
    (n : dist a b < β/2) : Transverse c b (β/2) := by
  intro r
  have e : ‖a‖ ≤ ‖a - r • c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm c a,o]
    linarith only [sq_nonneg ‖r • c‖]
  rw [dist_eq_norm] at n
  linarith only [n,m,e,norm_sub_le_norm_sub_add_norm_sub a b (r • c)]

theorem far (a : IsMaxOn (fun y => ⟪c,y⟫) (closure D) x)
    (hc : c ≠ 0) (p : 0 < h) :
    x + (h/‖c‖) • c ∉ thickening h (closure D) := by
  intro q
  obtain ⟨y,hy,e⟩ := Metric.mem_thickening_iff.mp q
  have l : 0 ≤ ⟪x-y,c⟫ := by
    rw [real_inner_comm,inner_sub_right]
    exact sub_nonneg.mpr (a hy)
  rw [dist_eq_norm,show x + (h/‖c‖) • c - y = (x-y) + (h/‖c‖) • c by abel] at e
  have j := div_pos p (norm_pos_iff.mpr hc)
  have k := pow_lt_pow_left₀ e (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos j,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc),real_inner_smul_right] at k
  linarith only [k,sq_nonneg ‖x-y‖,mul_nonneg j.le l]

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
