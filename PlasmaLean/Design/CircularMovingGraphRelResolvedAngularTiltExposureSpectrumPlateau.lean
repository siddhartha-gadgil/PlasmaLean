/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSaturation

/-! # Uniform access to every strict sublevel of saturation -/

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

theorem mode_mono (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2)
    (p : 0 ≤ s) (q : s ≤ t) :
    ‖P (Relaxation.average d₀.profile.data i s)‖ ≤
      ‖P (Relaxation.average d₀.profile.data i t)‖ := by
  rcases q.eq_or_lt with q|q
  · rw [q]
  exact (h.norm_lt (average_along d₀ r p) (average_increase d₀ h r p q)).le

theorem mode_floor (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2)
    (p : ∀ i, 0 ≤ α i) (j : 0 ≤ U) (l : U ≤ α i * (2*U)) :
    energyRate ‖P (Relaxation.average d₀.profile.data i U)‖ ≤ energyRay d₀ α P (2*U) := by
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (mode_mono h r j l).trans
    (h.norm_le (average_along d₀ r (mul_nonneg (p i) (by positivity))) ?_)
  rcases r with rfl|rfl
  · rw [Relaxation.profile,add_sub_cancel_left]
    exact average_along d₀ (.inr rfl) (mul_nonneg (p 2) (by positivity))
  rw [Relaxation.profile,add_sub_cancel_right]
  exact average_along d₀ (.inl rfl) (mul_nonneg (p 0) (by positivity))

theorem plateau_uniform (d₀ : BalancedPulse b W S w Λ L F hi rate) (l : 0 < η) :
    ∃ U ≥ (1:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → 0 < intensity α →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H}, ‖P‖ ≤ 1 → Visible (current₀ d₀) P →
      critical d₀ P - η ≤ energyRay d₀ (shares α) P U := by
  obtain ⟨U,h,y,z⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((plateau_near d₀ 0 l).and (plateau_near d₀ 2 l))).exists
  refine ⟨2*U,by linarith,?_⟩
  intro α p v H _ _ P a o
  have k := shares_sum v
  have g := zero_le_one.trans h
  rcases le_total (shares α 0) (shares α 2) with u|u
  · have n : U ≤ shares α 2 * (2*U) := by
      nlinarith only [mul_le_mul_of_nonneg_right u g,congrArg (· * U) k]
    exact ((sub_le_sub (min_le_right ..) le_rfl).trans (z P a)).trans
      (mode_floor o (.inr rfl) (shares_pos p) g n)
  have n : U ≤ shares α 0 * (2*U) := by
    nlinarith only [mul_le_mul_of_nonneg_right u g,congrArg (· * U) k]
  exact ((sub_le_sub (min_le_left ..) le_rfl).trans (y P a)).trans
    (mode_floor o (.inl rfl) (shares_pos p) g n)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
