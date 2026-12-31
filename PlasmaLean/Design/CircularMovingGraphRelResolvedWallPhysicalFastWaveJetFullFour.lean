/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullInvisible

/-! # Exactly four effective rate coordinates in the full coefficient -/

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


open Onset.Exposure Spectral

variable {A B : Fin 6 → ℝ≥0∞}

theorem state_seed (d : Loaded b W S w Λ) (e : ∀ j : Fin 6, j < 3 → A j = B j) :
    Full.state d A = Full.state d B := by
  funext z
  by_cases h : z.2.1 < 3
  · unfold Full.state
    apply Finset.sum_congr rfl
    intro k _
    simp only [Full.attenuate,e _ h]
  rw [Full.absent d _ _ h,Full.absent d _ _ h]

theorem cubeJet_four (r : Physical d L hi α K) (m : b.Q ≤ L)
    (e : ∀ j : Fin 6, j ≠ 3 → j ≠ 5 → A j = B j) :
    cubeJet r A = cubeJet r B := by
  unfold cubeJet orbitJet Spectral.term
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  unfold Spectrum.applyTo
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  have v : Full.state d (Full.stage (Full.decode A) s) =
      Full.state d (Full.stage (Full.decode B) s) := by
    refine state_seed d fun j u => ?_
    simp [Full.stage,Full.decode,e j (by omega) (by omega)]
  unfold Full.driver
  rw [show Full.force r (Full.stage (Full.decode A) s) =
    Full.force r (Full.stage (Full.decode B) s) by rw [Full.force,Full.force,v] ]
  refine Full.same_kernel r m fun j u v p _ => ?_
  simp [Spectrum.multiplier,Full.decode,e j u v]

theorem full_independent (r : Physical d L hi α K) (m : b.Q ≤ L)
    {ρ σ : Fin 6 → ℝ} (e : ∀ j : Fin 6, j ≠ 3 → j ≠ 5 → ρ j = σ j) (t : ℝ) :
    fullIncrement r ρ t = fullIncrement r σ t := by
  have z : fullJet r ρ t = fullJet r σ t := by
    rw [← cubeJet_real,← cubeJet_real]
    exact cubeJet_four r m fun j u v => by rw [Full.realTime,Full.realTime,e j u v]
  rw [fullIncrement,fullIncrement,z,Full.dipoles,Full.dipoles]
  congr 2
  funext s
  simp only [Relaxation.deficit,e 0 (by norm_num) (by norm_num),e 2 (by norm_num) (by norm_num)]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
