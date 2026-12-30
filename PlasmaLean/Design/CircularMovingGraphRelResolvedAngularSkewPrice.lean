/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewSeparated

/-! # A uniform positive directional floor over all nonnegative rates, including infinity -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)


open Onset.Skew

variable {σ : ℝ}



/-- For a direction with nonzero projected current the directional
coefficient also grows quadratically in the summed active rates. -/
theorem weighted_floor (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (a : 0 < δ) :
    let D := rim v w Λ δ
    ∃ m > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖pair dc D e‖)^2 ≤ price D e (affine dc s t) := by
  intro D
  obtain ⟨m,q,h⟩ := Onset.Skew.floor (separated r p a)
  let K := pressureUnit * SI.light^3
  have j : 0 < K := by norm_num [K,pressureUnit,Fusion.keV,SI.light]
  refine ⟨K*m^2/8,by positivity,?_⟩
  intro e n s i t l
  have k := h e n s i t l
  rw [affine_probe] at k
  calc
    _ = K * (m*(1+(s+t)*‖pair dc D e‖))^2 / 8 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k _) j.le) (by norm_num)

theorem all_rates (r : Measurement dc) (p : ∀ i, 0 ≤ α i) (a : 0 < δ) :
    let D := rim v w Λ δ
    ∃ m > (0:ℝ), (∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m ≤ price D e (affine dc s t)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 → m/2*t^4 < joules dc D e t := by
  intro D
  obtain ⟨m,b,c⟩ := weighted_floor r p a
  have j : ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m ≤ price D e (affine dc s t) := by
    intro e n s i t l
    exact le_trans (le_mul_of_one_le_right b.le
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (add_nonneg i l) (norm_nonneg _)))))
      (c e n s i t l)
  refine ⟨m,b,j,?_⟩
  have h := uniform_quartic dc D ((slope_iff dc r p).mpr rfl) (half_pos b)
  filter_upwards [h,self_mem_nhdsWithin] with t y k e n
  apply (lt_div_iff₀ (pow_pos (show 0 < t from k) 4)).mp
  have u := j e n _ (p 0) _ (p 2)
  linarith only [u,(abs_lt.mp (y e n)).1]

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
