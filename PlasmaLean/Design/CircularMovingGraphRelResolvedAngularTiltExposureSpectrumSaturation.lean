/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSharp

/-! # Pure-mode saturation levels of a fixed detector -/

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


variable {i : Fin 6}

/-- Saturated meter response on a single active mode. -/
def plateau (d : BalancedPulse b W S w Λ L F hi rate)
    (P : MaxwellGroup.State →L[ℝ] H) (i : Fin 6) :=
  energyRate ‖P (Relaxation.share d.profile.data i)‖

/-- Critical activation level uniform in the two active fractions. -/
def critical (d : BalancedPulse b W S w Λ L F hi rate)
    (P : MaxwellGroup.State →L[ℝ] H) :=
  min (plateau d P 0) (plateau d P 2)

theorem plateau_pos (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2) :
    0 < plateau d₀ P i := energyRate_pos
  (norm_pos_iff.mpr (h.bright (share_forward d₀ r)).nonzero)

theorem critical_pos (h : Visible (current₀ d₀) P) : 0 < critical d₀ P :=
  lt_min (plateau_pos h (.inl rfl)) (plateau_pos h (.inr rfl))

theorem below_plateau (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2)
    (l : 0 ≤ U) :
    energyRate ‖P (Relaxation.average d₀.profile.data i U)‖ < plateau d₀ P i :=
  energyRate_strict (norm_nonneg _) (h.norm_lt
    (average_along d₀ r l) (average_gap d₀ h r l))

theorem plateau_near (d₀ : BalancedPulse b W S w Λ L F hi rate) (i : Fin 6)
    (l : 0 < η) :
    ∀ᶠ U : ℝ in atTop, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (P : MaxwellGroup.State →L[ℝ] H), ‖P‖ ≤ 1 →
      plateau d₀ P i - η ≤ energyRate ‖P (Relaxation.average d₀.profile.data i U)‖ := by
  have n : 0 < ‖Relaxation.share d₀.profile.data i‖ + 1 := by positivity
  obtain ⟨ε,k,e⟩ := energy_close l n
  filter_upwards [(Metric.tendsto_nhds.mp (average_full d₀.profile.data i)) ε k] with U g
  intro H _ _ P u
  rw [dist_eq_norm] at g
  have x := (contraction u _).trans g.le
  rw [map_sub] at x
  have b := e _ _ (norm_nonneg _) (norm_nonneg _)
    ((contraction u _).trans (le_add_of_nonneg_right zero_le_one))
    ((abs_norm_sub_norm_le ..).trans x)
  unfold plateau
  linarith only [(abs_le.mp b).1]

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
