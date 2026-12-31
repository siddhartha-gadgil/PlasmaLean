/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumMean

/-! # The tritium angular orbit at arbitrary finite or infinite exposure -/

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


namespace Exposure
namespace Spectrum

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}

variable (a : Spectrum) (d₀ : BalancedPulse b W S w Λ L F hi rate)

def seedAt (s : ℝ) := if 1 ∈ a.lost then resting d₀ else orbit d₀ (a.k 1*s)

theorem seed_test (h : 0 ≤ s) : TestProfile (a.seedAt d₀ s) := by
  unfold seedAt
  split
  · exact resting_test d₀
  exact orbit_test d₀ (mul_nonneg (a.pos 1) h)

theorem uniform_seed (h : 0 ≤ s) : UniformSeed d₀ (a.seedAt d₀ s) := by
  unfold seedAt
  split
  · exact resting_seed d₀
  exact orbit_seed d₀ (mul_nonneg (a.pos 1) h)

theorem driver_ae (h : 0 ≤ s) :
    ⇑(a.driver d₀ s) =ᵐ[Species.ν] drive d₀ (a.seedAt d₀ s) := by
  unfold driver seedAt
  split
  · exact finalSource_ae d₀
  exact source_ae d₀ (mul_nonneg (a.pos 1) h)

theorem seed_even (s : ℝ) (z p : Space) :
    a.seedAt d₀ s (z,1,-p) = a.seedAt d₀ s (z,1,p) := by
  unfold seedAt
  split
  · exact resting_even d₀ z p
  rw [orbit_eq d₀ (a.k 1*s) (z,1,-p),orbit_eq d₀ (a.k 1*s) (z,1,p),orbit_zero,Tritium.even_T,resting_even]
  simp

theorem seed_upper (h : 0 ≤ s) (z : Species.Phase) :
    a.seedAt d₀ s z ≤ resting d₀ z + orbit d₀ 0 z := by
  have j := ((resting_seed d₀).cap z).1
  have i := ((orbit_seed d₀ (s:=0) le_rfl).cap z).1
  unfold seedAt
  split
  · exact le_add_of_nonneg_right i
  rw [orbit_eq]
  have n : Real.exp (-(6/‖z.2.2‖^3)*(a.k 1*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (mul_nonneg (a.pos 1) h))
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (sub_le_self _ j)
    (Real.exp_pos _).le).trans (mul_le_of_le_one_left i n)) _

theorem speed_limit (h : 0 ≤ s) (z : Space) :
    1000000 * (∫ p, a.seedAt d₀ s (z,1,p) * speedSq p) ≤ 6 * total d₀ z := by
  have b := speed_integrable (launch_test d₀.profile.data) z
  have i := integral_mono (speed_integrable (a.seed_test d₀ h) z)
    ((speed_integrable (resting_test d₀) z).add b) (fun p => by
      rw [Pi.add_apply,← add_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [orbit_zero] using a.seed_upper d₀ h (z,1,p)) (speedSq_nonneg p))
  rw [integral_add' (speed_integrable (resting_test d₀) z) b,resting_speed] at i
  linarith only [i,tritium_trace d₀ z]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
