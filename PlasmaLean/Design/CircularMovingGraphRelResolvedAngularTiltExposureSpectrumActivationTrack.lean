/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumGainStep

/-! # Uniqueness of each exposure root and timing of activation -/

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


theorem activation_tracked (w : Rise d₀ P a U j) (h : Visible (current₀ d₀) P)
    (r : 0 < j) (k : 1 < a) (l : g ≤ factor d₀ j)
    (p : ∀ i, 0 ≤ α i) (v : 0 < intensity α)
    (i : η ∈ Ioo (0:ℝ) 1) (n : 1+η ≤ g) (u : 1 < (1-η)*g)
    (o : σ ∈ Ioc (0:ℝ) 1) (m : Readout d₀ dc P Y G)
    (x : Stable (perSquare Y) (energyRay d₀ α P) σ η)
    (q : 0 < U) (y : a*U/σ ≤ intensity α)
    (e : E ∈ Ioc (0:ℝ) (energyRay d₀ α P (U/intensity α))) :
    Tracked (perSquare Y) (energyRay d₀ α P) E σ a := by
  have z : a*(U/intensity α) ≤ σ := by
    rw [← mul_div_assoc,div_le_iff₀ v]
    exact (div_le_iff₀' o.1).mp y
  have b : ContinuousOn Y (Ioc (0:ℝ) σ) :=
    (continuous m).mono (Ioc_subset_Ioc_right (o.2.trans (by norm_num)))
  exact tracked k i n u (div_pos q v) z (ray_cont p) ray_zero (ray_strict h p v)
    (fun _ t => w.growth h m.bound r k l p v t)
    (b.div (continuousOn_id.pow 2) fun _ ht => (pow_pos ht.1 2).ne') x e

theorem exposure_scaling (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (α : Fin 6 → ℝ) (P : MaxwellGroup.State →L[ℝ] H) (z : ℝ) :
    energyRay d₀ (shares α) P z = energyRay d₀ α P (z/intensity α) := by
  simp only [energyRay,shares,div_mul_eq_mul_div,mul_div_assoc]

/-- The unique positive model exposure uses the active fractions,
independently of the size of their sum. -/
theorem exposure_crossing (p : 0 < intensity α)
    (w : Tracked (perSquare Y) (energyRay d₀ α P) E σ a) :
    ∃ z > (0:ℝ), energyRay d₀ (shares α) P z = E ∧
      (∀ x > (0:ℝ), energyRay d₀ (shares α) P x = E → x = z) ∧
      Crossing (perSquare Y) E σ (z / (a*intensity α)) (a*z/intensity α) := by
  obtain ⟨t,o,k,l,m⟩ := w
  refine ⟨t*intensity α,mul_pos o p,?_,?_,?_⟩
  · rwa [exposure_scaling,mul_div_cancel_right₀ _ p.ne']
  · intro x u h
    rw [exposure_scaling] at h
    exact (div_eq_iff p.ne').mp (l _ (div_pos u p) h)
  rwa [mul_comm a (intensity α),← div_div,
    mul_div_cancel_right₀ _ p.ne',mul_div_assoc,mul_div_cancel_right₀ _ p.ne']

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
