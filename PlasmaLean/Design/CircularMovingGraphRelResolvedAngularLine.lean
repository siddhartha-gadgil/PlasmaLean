/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAcute

/-! # A quantitative finite-device obstruction to a zero quartic coefficient -/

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



variable {W' : Set Space} {L' : ℝ} {rate' : Fin 6 → ℝ → ℝ}
    (d : BalancedPulse b W S w Λ L F hi rate)
    (d' : BalancedPulse b W' S w Λ L' F hi rate')




/-- The change in slope projected onto the launched current. -/
def currentLoss (s t : ℝ) : ℝ :=
    s * (-⟪scatter d.profile.data 0,current₀ d⟫) +
    t * (-⟪scatter d.profile.data 2,current₀ d⟫) - ⟪intercept d,current₀ d⟫

theorem projected_loss (s t : ℝ) :
    currentLoss d s t = -⟪affine d s t,current₀ d⟫ := by
  simp only [currentLoss,affine,inner_add_left,real_inner_smul_left]
  ring

theorem rate_lower (s t : ℝ) :
    |currentLoss d s t| / ‖current₀ d‖ ≤ ‖affine d s t‖ := by
  rw [projected_loss,abs_neg,div_le_iff₀ (norm_pos_iff.mpr (current_nonzero d))]
  exact abs_real_inner_le_norm _ _

theorem currentLoss_strict {s t s' t' : ℝ}
    (i : s ≤ s') (j : t ≤ t') (u : s < s' ∨ t < t') :
    currentLoss d s t < currentLoss d s' t' := by
  obtain ⟨_,_,_,a,b⟩ := coefficients_pos d
  unfold currentLoss
  apply sub_lt_sub_right
  rcases u with o | o
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right o (neg_pos.mpr a))
      (mul_le_mul_of_nonneg_right j (neg_nonneg.mpr b.le))
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right i (neg_nonneg.mpr a.le))
    (mul_lt_mul_of_pos_right o (neg_pos.mpr b))


/-- The exceptional rate pairs lie in one line of strictly negative slope.
At all other pairs the true electric energy is nonzero for every sufficiently
small positive time, with a computable lower bound on its quartic limit. -/
theorem quartic_off_line (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (h : currentLoss d' (α 0) (α 2) ≠ 0) :
    let A := pressureUnit * SI.light^3
    let m := A * (|currentLoss d' (α 0) (α 2)| / ‖current₀ d'‖)^2 / 8
    ∃ B : ℝ, 0 < m ∧ m ≤ B ∧
      Tendsto (fun t : ℝ => electricJoules dc t / t^4) (𝓝[>] 0) (𝓝 B) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, m/2*t^4 < electricJoules dc t := by
  intro A m
  have a : 0 < A := by norm_num [A,pressureUnit,Fusion.keV,SI.light]
  have n := norm_pos_iff.mpr (current_nonzero d')
  have z : 0 < m := by unfold m; positivity
  let B := A * ‖affine d' (α 0) (α 2)‖^2 / 8
  have i : m ≤ B := by
    unfold m B
    gcongr
    exact rate_lower d' _ _
  have l := affine_quartic d' r p
  refine ⟨B,z,i,l,?_⟩
  filter_upwards [l.eventually (eventually_gt_nhds
    ((half_lt_self z).trans_le i)),self_mem_nhdsWithin] with t h u
  exact (lt_div_iff₀ (pow_pos (show 0 < t from u) 4)).mp h

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
