/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumStream
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesColdRest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveIntercept

/-! # Screened release currents and their spatial divergence -/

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

theorem seed_input (h : 0 ≤ s) : Input L (a.seedAt d₀ s) := by
  unfold seedAt
  split
  · exact resting_input d₀
  exact orbit_input d₀ (mul_nonneg (a.pos 1) h)

def drift (s t : ℝ) (z : Species.Phase) :=
  a.multiplier t z.2 * transport d₀ (a.seedAt d₀ s) z

theorem drift_mem (h : 0 ≤ s) (t : ℝ) :
    MemLp (a.drift d₀ s t) 2 Species.ν := by
  have k := a.mask t
  refine (transport_mem d₀ (a.seed_input d₀ h)).of_le_mul (c:=1)
    ((k.meas.comp measurable_snd).aestronglyMeasurable.mul
      (transport_mem d₀ (a.seed_input d₀ h)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [drift,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (k.bd _) (norm_nonneg _)

theorem drift_off (h : 0 ≤ s) (t : ℝ) :
    ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → a.drift d₀ s t z = 0 := by
  filter_upwards with z r
  have k : L < ‖z.2.2‖ :=
    lt_of_not_ge (fun n => r ⟨trivial,mem_closedBall_zero_iff.mpr n⟩)
  have e : Angular.slot (a.seedAt d₀ s) z.2.1 =ᶠ[𝓝 (z.1,z.2.2)] 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (continuous_norm.continuousAt.eventually (lt_mem_nhds k))] with y l
    exact not_ne_iff.mp fun b => (show L < ‖y.2‖ from l).not_ge
      ((a.seed_input d₀ h).cap (y.1,z.2.1,y.2) b)
  rw [drift,transport,advect,Angular.derivative,e.fderiv_eq,fderiv_zero]
  exact mul_zero _

def spatial (s t : ℝ) :=
  toCurrent (chargeUnit ε) L (Tritium.screen 1 (a.drift d₀ s t))

theorem spatial_eq (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ∀ᵐ z, Sensor.direction e (a.spatial d₀ s t z) =
      chargeUnit ε * fieldDiv (a.packetRow d₀ s t e) z := by
  filter_upwards [Tritium.screen_current (chargeUnit ε) 1 e
    (a.drift_mem d₀ h t) (a.drift_off d₀ h t)] with z y
  rw [spatial,y,← packet_stream a d₀ h t _ _ _ (magnetic v w Λ),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by
    simp only [drift,transport,mobility,real_inner_comm e]
    ring)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
