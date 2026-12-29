/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSolution

/-! # A common time window for shell velocities bounded in norm -/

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

variable {L : ℝ}

/-- Bounds on the particle velocities control displacement for every label. -/
theorem label_displacement_le (r : Regular P) (e : P 0 = Homeomorph.refl _) (k : Convex ℝ I)
    (z : 0 ∈ I) (ht : t ∈ I) (w : ∀ s ∈ I, ‖Material.velocity P s x‖ ≤ L) :
    ‖P t x - x‖ ≤ L * |t| := by
  have a := k.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (rate_R r s x).hasDerivWithinAt) w z ht
  simpa only [e,Homeomorph.refl_apply,id_eq,sub_zero,Real.norm_eq_abs] using a

/-- The window is chosen before the velocity field or trajectory. -/
theorem Cut.clock (a : Cut φ D E) (o : 0 < T) (l : 0 < L) :
    ∃ τ ∈ Ioc 0 T, ∀ {P : ℝ → Space ≃ₜ Space},
      Regular P → P 0 = Homeomorph.refl _ →
      (∀ s ∈ Icc 0 τ, ∀ x, ‖Material.velocity P s x‖ ≤ L) →
      ∀ t ∈ Icc 0 τ, ∀ x, |φ (P t x) - φ x| < 1/128 := by
  obtain ⟨δ,p,h⟩ := Metric.uniformContinuous_iff.mp
    (a.compact.uniformContinuous_of_continuous a.smooth.continuous) (1/128) (by norm_num)
  let τ := min (δ/2/L) T
  have q : τ ∈ Ioc 0 T := ⟨lt_min (div_pos (half_pos p) l) o,min_le_right _ _⟩
  refine ⟨τ,q,?_⟩
  intro P r e b t ht x
  have j := label_displacement_le r e (convex_Icc _ _) (left_mem_Icc.mpr q.1.le) ht (fun s hs => b s hs x)
  have u : L*t ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ l).mp (ht.2.trans (min_le_left _ _))
  rw [abs_of_nonneg ht.1] at j
  rw [← Real.dist_eq]
  exact h (by rw [dist_eq_norm]; exact (j.trans u).trans_lt (half_lt_self p))

theorem joined_le (l : ‖c‖ ≤ L) (b : ∀ x ∈ band φ (1/8) (7/8), ‖U t x‖ ≤ L)
    (x : Space) : ‖joined φ c U t x‖ ≤ L := by
  unfold joined
  split
  · rw [norm_zero]
    exact (norm_nonneg _).trans l
  split
  · exact l
  exact b x ⟨by linarith,by linarith⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
