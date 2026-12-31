/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullContinuous

/-! # Strong continuity and boundedness of the full collision and drift source -/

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
/-- Every lost coordinate stays completely damped, including at the
right trace of normalized time zero. -/
def stage (a : Spectrum) (s : ℝ) (i : Fin 6) : ℝ≥0∞ :=
  if i ∈ a.lost then ⊤ else ENNReal.ofReal (a.k i*s)

theorem stage_cont (a : Spectrum) : Continuous (stage a) := by
  apply continuous_pi
  intro i
  unfold stage
  by_cases k : i ∈ a.lost
  · simp [k,continuous_const]
  simp only [ite_eq_right k]
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id')

variable (r : Physical d L hi α K) (p : b.Q ≤ L)

def force (A : Fin 6 → ℝ≥0∞) := pack (drive r (state d A))

def driver (a : Spectrum) (s : ℝ) := force r (stage a s)

include p in
theorem force_cont : Continuous (force r) := by
  have k : Continuous (fun A => pack (scattering r (state d A))) := by
    obtain ⟨k,_,u⟩ := packed_cost r p
    rw [continuous_iff_continuousAt]
    intro A
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have q := (tendsto_iff_norm_sub_tendsto_zero.mp
      ((state_cont d).continuousAt (x:=A))).const_mul k
    rw [mul_zero] at q
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun B => u (state_input d p B) (state_input d p A)) q
  refine (k.sub (stream_cont d)).congr ?_
  intro A
  exact pack_sub (scattering_mem r p (state_input d p A)) (transport_mem d (state_input d p A))

include p in
theorem driver_cont (a : Spectrum) : Continuous (driver r a) :=
  (force_cont r p).comp (stage_cont a)

include p in
theorem force_bound : ∃ B > (0:ℝ), ∀ A, ‖force r A‖ ≤ B := by
  obtain ⟨B,u⟩ := isCompact_univ.exists_bound_of_continuousOn (force_cont r p).continuousOn
  exact ⟨max 1 B,lt_max_of_lt_left zero_lt_one,fun A => (u A (mem_univ _)).trans (le_max_right ..)⟩

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
