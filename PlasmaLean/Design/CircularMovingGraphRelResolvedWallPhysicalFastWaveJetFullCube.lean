/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullSI

/-! # Compactification of the simultaneous six-species exposure vector -/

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
def decode (A : Fin 6 → ℝ≥0∞) : Spectrum where
  k i := (A i).toReal
  lost := {i | A i = ⊤}
  pos _ := ENNReal.toReal_nonneg
  zero i e := by change A i = ⊤ at e; simp [e]

theorem decode_real (α : Fin 6 → ℝ) (t : ℝ) :
    decode (realTime α t) = Spectrum.atTime α t := by
  have h : {i | ENNReal.ofReal (α i*t) = ⊤} = ∅ := by ext; simp
  have k : (fun i => (ENNReal.ofReal (α i*t)).toReal) =
      (fun i => max 0 (α i*t)) := by
    funext i
    rcases le_total 0 (α i*t) with v | v
    · exact (ENNReal.toReal_ofReal v).trans (max_eq_right v).symm
    rw [ENNReal.ofReal_of_nonpos v,ENNReal.toReal_zero,max_eq_left v]
  simp only [decode,realTime,Spectrum.atTime,Spectrum.finite,k,h]

theorem stage_decode (p : 0 < s) (i : Fin 6) :
    stage (decode A) s i = A i * ENNReal.ofReal s := by
  by_cases j : A i = ⊤
  · simpa [stage,decode,j] using
      (ENNReal.top_mul (ENNReal.ofReal_pos.mpr p).ne').symm
  simp [stage,decode,j,ENNReal.ofReal_mul,ENNReal.ofReal_toReal]

theorem stage_cube (p : 0 < s) :
    Continuous (fun A => stage (decode A) s) := by
  apply continuous_pi
  intro i
  simp only [stage_decode p]
  exact (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp (continuous_apply _)

theorem multiplier_cube (p : 0 < s) (z : Species.Momentum) :
    Continuous (fun A => (decode A).multiplier s z) := by
  by_cases j : ‖z.2‖ = 0
  · simp [Spectrum.multiplier,j,continuous_const]
  have k : 0 < ‖z.2‖ := lt_of_le_of_ne' (norm_nonneg _) j
  refine ((decay_cont (show 0 < 2*s/‖z.2‖^3 by positivity)).comp
    (continuous_apply z.1)).congr (fun A => ?_)
  simp only [Function.comp_apply,decay,Spectrum.multiplier,j,or_false,decode,mem_ofPred_eq,
    max_eq_right p.le]
  split
  · rfl
  congr 1
  ring

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
