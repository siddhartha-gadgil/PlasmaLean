/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimDuration

/-! # Continuity and uniform amplitude difference for the evolving prediction -/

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


theorem wavePair_continuous (r : Physical d L hi α K) (p : b.Q ≤ L) : Continuous (wavePair r) := by
  rw [continuous_iff_continuousAt]
  intro t
  have s (j : Fin 6) : Tendsto (fun u => ENNReal.ofReal (α j*u)) (𝓝 t)
      (𝓝 (ENNReal.ofReal (α j*t))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id')).continuousAt
  have u : Tendsto (fun t => prediction r (α 0) (α 2) (α 1*t) (α 4*t)) (𝓝 t)
      (𝓝 (extendedJet r (α 0) (α 2) (ENNReal.ofReal (α 1*t)) (ENNReal.ofReal (α 4*t)))) :=
    tendsto_const_nhds.add (transition_limit r p (s 1) (s 4))
  rw [← ordinary_pair] at u
  exact u.const_smul _

theorem wavePair_spread (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) :
    ∃ B > (0:ℝ), ∀ {α : Fin 6 → ℝ} {K : ℝ} (r : Physical d L hi α K),
      ∀ D : Set Space, ∀ e : Space, ‖e‖ = 1 → ∀ t : ℝ,
        |‖Sensor.probe D e (wavePair r t)‖ - amplitude r D e| ≤ B := by
  obtain ⟨B,j,k⟩ := transition_bounded r₀ p
  refine ⟨2*(B+B),by positivity,?_⟩
  intro α K r D e n t
  rw [amplitude,← wavePair_zero r]
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [← map_sub,wavePair,wavePair,← smul_sub,prediction,prediction,add_sub_add_left_eq_sub]
  apply ((Sensor.probe D e).le_of_opNorm_le (Relaxation.probe_cap D n) _).trans
  rw [one_mul,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (k _ _) (k _ _)))
    (by norm_num)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
