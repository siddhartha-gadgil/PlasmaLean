/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastMonotone

/-! # Two launch-only calibration readings for a detector -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)

open Onset.Relaxation
namespace Forecast

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {P : MaxwellGroup.State →L[ℝ] G} {i : Fin 6}
  {x₁ x₂ : ℝ}

variable (d : Loaded b W S w Λ)

/-- Smaller of the two unit-exposure active responses, clipped to one. -/
def brightness (P : MaxwellGroup.State →L[ℝ] G) :=
  min 1 (min (‖P (Relaxation.average d.profile.data 0 1)‖)
    (‖P (Relaxation.average d.profile.data 2 1)‖))

theorem brightness_pos (h : Visible (entry d) P) :
    0 < brightness d P :=
  lt_min zero_lt_one (lt_min
    (norm_pos_iff.mpr (average_bright d h (.inl rfl) zero_lt_one).nonzero)
    (norm_pos_iff.mpr (average_bright d h (.inr rfl) zero_lt_one).nonzero))

theorem brightness_le (P : MaxwellGroup.State →L[ℝ] G) :
    brightness d P ≤ 1 := min_le_left ..

theorem brightness_visible :
    0 < brightness d (Sensor.probe D e) ↔ Sensor.probe D e (entry d) ≠ 0 := by
  refine ⟨fun h j => ?_,fun v => brightness_pos d (visible_probe v)⟩
  have k := probe_vanishes (average_along d (.inl rfl) zero_le_one) j
  have z : brightness d (Sensor.probe D e) ≤
      ‖Sensor.probe D e (Relaxation.average d.profile.data 0 1)‖ :=
    (min_le_right ..).trans (min_le_left ..)
  rw [k,norm_zero] at z
  exact h.not_ge z

theorem profile_lower (h : Visible (entry d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    brightness d P/2 * min 1 (x₁+x₂) ≤ ‖P (Relaxation.profile d.profile.data x₁ x₂)‖ := by
  let m := brightness d P
  have a : 0 < m := brightness_pos d h
  have g (j : Fin 6) (r : j = 0 ∨ j = 2) :
      m ≤ ‖P (Relaxation.average d.profile.data j 1)‖ := by
    rcases r with rfl|rfl
    · exact (min_le_right ..).trans (min_le_left ..)
    exact (min_le_right ..).trans (min_le_right ..)
  have j (i) (r : i = 0 ∨ i = 2) (s) (u : 0 ≤ s) :
      m * min 1 s ≤ ‖P (Relaxation.average d.profile.data i s)‖ :=
    (mul_le_mul_of_nonneg_right (g i r) (le_min zero_le_one u)).trans (average_lower d h r u)
  have w : m * min 1 x₁ ≤ ‖P (Relaxation.profile d.profile.data x₁ x₂)‖ := by
    refine (j 0 (.inl rfl) x₁ p).trans (h.norm_le (average_along d (.inl rfl) p) ?_)
    rw [Relaxation.profile,add_sub_cancel_left]
    exact average_along d (.inr rfl) q
  have y : m * min 1 x₂ ≤ ‖P (Relaxation.profile d.profile.data x₁ x₂)‖ := by
    refine (j 2 (.inr rfl) x₂ q).trans (h.norm_le (average_along d (.inr rfl) q) ?_)
    rw [Relaxation.profile,add_sub_cancel_right]
    exact average_along d (.inl rfl) p
  change m/2 * _ ≤ _
  linarith only [w,y,mul_le_mul_of_nonneg_left (min_add p q) a.le]

end Forecast

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
