/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionIdentity

/-! # Sign and exact vanishing locus of the total self-energy coefficient -/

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
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

variable (d : Loaded b W S w Λ) {A : Fin 6 → ℝ≥0∞}

theorem retainedLoss_cont : Continuous (retainedLoss d) :=
  (crossLoss_cont d).sub (((endpoint_cont d.profile.data).norm.pow 2).div_const 2)

theorem retainedLoss_only (A B : Fin 6 → ℝ≥0∞) (h : A 0 = B 0) (g : A 2 = B 2) :
    retainedLoss d A = retainedLoss d B := by
  rw [retainedLoss,retainedLoss,crossLoss,crossLoss,induction_only _ A B h g,endpoint_only _ A B h g]

theorem retainedLoss_zero (p : A 0 = 0) (q : A 2 = 0) : retainedLoss d A = 0 := by
  simp [retainedLoss,crossLoss_zero d p q,endpoint_zero _ p q]

theorem retainedLoss_top (p : A 0 = ⊤) (q : A 2 = ⊤) : retainedLoss d A = 0 := by
  rw [retainedLoss,crossLoss_top d p q,endpoint_top d p q,sub_self]

theorem retainedLoss_pos (h : 0 < A 0 ∨ 0 < A 2) (k : A 0 ≠ ⊤ ∨ A 2 ≠ ⊤) :
    0 < retainedLoss d A := by
  rw [retainedLoss_formula]
  exact intervalIntegral.integral_pos zero_lt_one (overlap_cont d A).continuousOn
    (fun _ a => (positive_overlap d h k a.1).le)
    ⟨1,⟨zero_le_one,le_rfl⟩,positive_overlap d h k zero_lt_one⟩

theorem retainedLoss_bounds (A : Fin 6 → ℝ≥0∞) :
    0 ≤ retainedLoss d A ∧
    (retainedLoss d A = 0 ↔ (A 0 = 0 ∧ A 2 = 0) ∨ (A 0 = ⊤ ∧ A 2 = ⊤)) := by
  by_cases k : A 0 = 0 ∧ A 2 = 0
  · simp [k,retainedLoss_zero d k.1 k.2]
  by_cases j : A 0 = ⊤ ∧ A 2 = ⊤
  · simp [j,retainedLoss_top d j.1 j.2]
  have p := retainedLoss_pos d (A:=A)
    ((not_and_or.mp k).imp (fun a => bot_lt_iff_ne_bot.mpr a)
      (fun a => bot_lt_iff_ne_bot.mpr a)) (not_and_or.mp j)
  exact ⟨p.le,iff_of_false p.ne' (not_or.mpr ⟨k,j⟩)⟩

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
