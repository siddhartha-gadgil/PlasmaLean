/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimStream

/-! # Projecting the truncated drift onto physical current -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (a : Spectrum) (d : Loaded b W S w Λ) (hL : b.Q ≤ L)
def drift (s t : ℝ) (z : Species.Phase) :=
  a.multiplier t z.2 * transport d (seedAt a d s) z

include hL in
theorem drift_mem (h : 0 ≤ s) (t : ℝ) :
    MemLp (drift a d s t) 2 Species.ν := by
  have k := a.mask t
  refine (transport_mem d (seed_input a d hL h)).of_le_mul (c:=1)
    ((k.meas.comp measurable_snd).aestronglyMeasurable.mul
      (transport_mem d (seed_input a d hL h)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [drift,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (k.bd _) (norm_nonneg _)
include hL in
theorem drift_off (h : 0 ≤ s) (t : ℝ) :
    ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → drift a d s t z = 0 := by
  filter_upwards with z r
  exact mul_eq_zero_of_right _ (outside d (seed_input a d hL h) (fun n => r ⟨trivial,
    mem_closedBall_zero_iff.mpr n⟩)).2

def spatial (L : ℝ) (s t : ℝ) :=
  toCurrent (chargeUnit ε) L (Tritium.screen 1 (drift a d s t))

include hL in
theorem spatial_eq (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ∀ᵐ z, Sensor.direction e (spatial a d L s t z) =
      chargeUnit ε * fieldDiv (packetRow a d s t e) z := by
  filter_upwards [Tritium.screen_current (chargeUnit ε) 1 e
    (drift_mem a d hL h t) (drift_off a d hL h t)] with z y
  rw [spatial,y,← packet_stream a d h t _ _ _ (LaunchStress.magnetic v w Λ),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by
    simp only [drift,transport,mobility,real_inner_comm e]
    ring)

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
