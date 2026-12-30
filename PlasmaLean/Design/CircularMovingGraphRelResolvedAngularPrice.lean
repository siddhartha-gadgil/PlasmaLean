/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCoercivity

/-! # Two-sided growth bounds and the exact quartic coefficient in physical units -/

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



def coefficient (s t : ℝ) := pressureUnit * SI.light^3 * ‖affine d s t‖^2 / 8

theorem coefficient_eq (s t : ℝ) :
    coefficient d s t =
      pressureUnit * SI.light^3 * energyPolynomial (intercept d) (scatter d.profile.data 0)
        (scatter d.profile.data 2) s t / 8 := by
  rw [coefficient,affine,expansion]

theorem coefficient_pos (n : affine d s t ≠ 0) : 0 < coefficient d s t := by
  have j : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  exact div_pos (mul_pos j (pow_pos (norm_pos_iff.mpr n) _)) (by norm_num)

theorem coefficient_growth (u : ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), affine d s t ≠ 0) :
    ∃ m > (0:ℝ), ∃ C > (0:ℝ), ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      coefficient d s t ∈ Icc (m*(1+s+t)^2) (C*(1+s+t)^2) := by
  obtain ⟨a,p,B,q,h⟩ := linear_growth d u
  let K := pressureUnit * SI.light^3
  have j : 0 < K := by norm_num [K,pressureUnit,Fusion.keV,SI.light]
  refine ⟨K*a^2/8,by positivity,K*B^2/8,by positivity,?_⟩
  intro s r t l
  obtain ⟨k,m⟩ := h s r t l
  constructor
  · calc
      _ = K * (a*(1+s+t))^2 / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k _) j.le) (by norm_num)
  calc coefficient d s t ≤ K * (B*(1+s+t))^2 / 8 := div_le_div_of_nonneg_right
         (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m _) j.le) (by norm_num)
       _ = _ := by ring

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
