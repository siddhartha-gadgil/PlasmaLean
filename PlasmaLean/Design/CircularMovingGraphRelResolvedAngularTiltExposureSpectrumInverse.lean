/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumActivationTrack

/-! # Two model inverses for the same detector history -/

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

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


/-- Invert both channels. In the normalized channel one may go all the way
to the model reading at any previously specified finite exposure `U`. -/
structure Inverse (d₀ : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ)
    (P : MaxwellGroup.State →L[ℝ] H) (Y : ℝ → ℝ) (a U E₀ E₁ σ : ℝ) : Prop where
  absolute : ∀ E ∈ Ioc (0:ℝ) E₀, Tracked Y (jouleRay d₀ α P) E σ a
  floor : E₁ ≤ energyRay d₀ (shares α) P U
  normalized : ∀ E ∈ Ioc (0:ℝ) (energyRay d₀ (shares α) P U),
    Tracked (perSquare Y) (energyRay d₀ α P) E σ a

theorem Inverse.exposure {E₀ E₁ : ℝ}
    (k : Inverse d₀ α P Y a U E₀ E₁ σ) (p : 0 < intensity α)
    (e : E ∈ Ioc (0:ℝ) (energyRay d₀ (shares α) P U)) :
    ∃ z > (0:ℝ), energyRay d₀ (shares α) P z = E ∧
      (∀ x > (0:ℝ), energyRay d₀ (shares α) P x = E → x = z) ∧
      Crossing (perSquare Y) E σ (z/(a*intensity α)) (a*z/intensity α) :=
  exposure_crossing p (k.normalized _ e)

theorem inverse (m : Readout d₀ dc P Y G) (h : Visible (current₀ d₀) P)
    (k : 0 < j) (y : Sees d₀ P j) {b : ℝ} (r : 0 < b) (w : Rise d₀ P a U b)
    (p : ∀ i, 0 ≤ α i) (v : 1 ≤ intensity α) (a₀ : 1 < a) (u₀ : 1 ≤ U)
    (i : η ∈ Ioo (0:ℝ) 1) (l : 1+η ≤ g) (u : 1 < (1-η)*g)
    (b₁ : g ≤ a^2) (b₂ : g ≤ factor d₀ b)
    (o : σ ∈ Ioc (0:ℝ) 1) (f : a*U/σ ≤ intensity α)
    (z : Stable (perSquare Y) (energyRay d₀ α P) σ η) :
    Inverse d₀ α P Y a U (jouleFloor j σ a) (energyRate (j/2)) σ := by
  have n := zero_lt_one.trans_le v
  have q := zero_lt_one.trans_le u₀
  refine ⟨fun _ e => joule_tracked h k y p v a₀ i l u b₁ o m z e,?_,?_⟩
  · have t := ray_floor h k y (shares_pos p) q (U:=1) le_rfl
      (by rw [Relaxation.intensity,shares_sum n,one_mul];exact u₀) zero_le_one
    rwa [mul_one] at t
  intro E e
  rw [exposure_scaling] at e
  exact activation_tracked w h r a₀ b₂ p n i l u o m z q f e

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
