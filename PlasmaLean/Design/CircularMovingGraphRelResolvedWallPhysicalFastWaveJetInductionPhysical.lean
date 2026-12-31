/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionSeparate

/-! # Simultaneous second-order prediction of the physical Maxwell fields -/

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

theorem two_term_physical (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      let U := physicalE ε (electricTerm r₀ α t)
      let V := physicalB ε (magneticTerm d α t)
      MemLp (r.system.E t - U) 2 volume ∧
      MemLp (r.system.B t - r.system.B 0 - V) 2 volume ∧
      (∫ z, ‖r.system.E t z - U z‖^2) +
        (∫ z, ‖r.system.B t z - r.system.B 0 z - V z‖^2) ≤ η*t^4 := by
  let B := scale (electricUnit ε) readE + scale (magneticUnit ε) readB
  have n : 0 ≤ B := add_nonneg (scale_nonneg ..) (scale_nonneg ..)
  let κ := Real.sqrt (η/(B+1))
  obtain ⟨c,q,k⟩ := two_term r₀ h (show 0 < κ by unfold κ; positivity)
  refine ⟨c,q,?_⟩
  intro α a K r t i U V
  have z : magneticTerm d α t + electricTerm r₀ α t =
      transient d α t + t^2 • secondJet r₀ (Spectral.Full.realTime α t) := by
    rw [magneticTerm,electricTerm,secondJet,smul_add]
    abel
  obtain ⟨⟨w,j⟩,⟨v,l⟩⟩ := separate r
    (show t ∈ Icc (0:ℝ) 10 from ⟨i.1.le,i.2.trans (q.2.trans (by norm_num))⟩)
    (magneticTerm d α t) (electricTerm r₀ α t) (magnetic_pure ..) (electric_pure r₀ h a i.1.le)
  refine ⟨w,v,(add_le_add j l).trans ?_⟩
  rw [← add_mul,z]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (k α a r t i) 2) n).trans ?_
  calc
    B*(κ*t^2)^2 ≤ (B+1)*(κ*t^2)^2 := by gcongr; linarith
    _ = (B+1)*κ^2*t^4 := by ring
    _ = η*t^4 := by rw [show κ^2 = _ from Real.sq_sqrt
      (show 0 ≤ η/(B+1) by positivity),mul_div_cancel₀ _ (show B+1 ≠ 0 by positivity)]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
