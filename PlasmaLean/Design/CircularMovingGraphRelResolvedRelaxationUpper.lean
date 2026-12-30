/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationDecrease

/-! # A common upper bound linear up to unit exposure and bounded afterwards -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}

def ceiling (d : BalancedPulse b W S w Λ L F hi rate) :=
  max ‖current₀ d‖ (‖slope d.profile.data 0‖ + ‖slope d.profile.data 2‖)

theorem ceiling_pos : 0 < ceiling d :=
  lt_of_lt_of_le (norm_pos_iff.mpr (current_nonzero d)) (le_max_left ..)

theorem contraction (u : ‖P‖ ≤ 1) (A : MaxwellGroup.State) : ‖P A‖ ≤ ‖A‖ :=
  (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) u)

theorem tangent_bound (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    ‖tangent d.profile.data x₁ x₂‖ ≤ ceiling d * (x₁+x₂) := by
  have m := le_max_right ‖current₀ d‖
    (‖slope d.profile.data 0‖ + ‖slope d.profile.data 2‖)
  have n : ‖slope d.profile.data 0‖ ≤ ceiling d :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans m
  have k : ‖slope d.profile.data 2‖ ≤ ceiling d :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans m
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg p,Real.norm_of_nonneg q,
    mul_comm (ceiling d),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left n p) (mul_le_mul_of_nonneg_left k q)

theorem profile_upper (h : Visible (current₀ d) P) (u : ‖P‖ ≤ 1)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    ‖P (profile d.profile.data x₁ x₂)‖ ≤ ceiling d * min 1 (x₁+x₂) := by
  rcases (add_nonneg p q).eq_or_lt with e|k
  · have a : x₁ = 0 := by linarith
    have b : x₂ = 0 := by linarith
    simp [a,b,profile,average_zero]
  rcases le_total 1 (x₁+x₂) with m|m
  · rw [min_eq_left m,mul_one]
    exact (profile_strict d h p q k).2.le.trans
      ((contraction u _).trans (le_max_left ..))
  rw [min_eq_right m]
  have j := secant_below d h p q k zero_lt_one
  simp only [secant,inv_one,one_smul,one_mul] at j
  exact j.le.trans ((contraction u _).trans (tangent_bound d p q))

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
