/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullVacuum

/-! # Masked current identities including every saturated launch limit -/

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

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
def finiteApprox (A : Fin 6 → ℝ≥0∞) (n : ℕ) (j : Fin 6) : ℝ :=
  if A j = ⊤ then n else (A j).toReal

theorem finiteApprox_pos (A : Fin 6 → ℝ≥0∞) (n : ℕ) (j : Fin 6) :
    0 ≤ finiteApprox A n j := by
  unfold finiteApprox
  split <;> positivity

theorem approximate (A : Fin 6 → ℝ≥0∞) :
    Tendsto (fun n => realTime (finiteApprox A n) 1) atTop (𝓝 A) := by
  rw [tendsto_pi_nhds]
  intro j
  by_cases u : A j = ⊤
  · simp only [finiteApprox,realTime,mul_one,u,ite_true]
    exact ENNReal.tendsto_ofReal_nhds_top.mpr tendsto_natCast_atTop_atTop
  simp only [finiteApprox,realTime,ite_eq_right u,mul_one,ENNReal.ofReal_toReal u]
  exact tendsto_const_nhds

theorem same_kernel (r : Physical d L hi α K) (hL : b.Q ≤ L)
    {a b : Spectrum} {s t : ℝ}
    (e : ∀ j : Fin 6, j ≠ 3 → j ≠ 5 → ∀ p, ‖p‖ ≠ 0 →
      a.multiplier s (j,p) = b.multiplier t (j,p)) :
    a.kernel (chargeUnit ε) L s (force r A) =
      b.kernel (chargeUnit ε) L t (force r A) := by
  have v := (force_cont r hL).continuousAt.tendsto.comp (approximate A)
  refine tendsto_nhds_unique
    ((a.kernel (chargeUnit ε) L s).continuous.continuousAt.tendsto.comp v)
    (((b.kernel (chargeUnit ε) L t).continuous.continuousAt.tendsto.comp v).congr'
      (Eventually.of_forall fun n => ?_))
  simp only [Function.comp_apply,Spectrum.kernel,ContinuousLinearMap.comp_apply,
    Exposure.Mask.read]
  exact (read_none (finite_ash r hL (finiteApprox_pos A n) zero_le_one) (a.mask s) (b.mask t)
    (fun y u v => e y.1 u v y.2)).symm

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
