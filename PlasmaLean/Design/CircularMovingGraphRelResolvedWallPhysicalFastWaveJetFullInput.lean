/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullPhase

/-! # Bounds for putting the exact angular packet into the source law -/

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
variable (d : Loaded b W S w Λ)
theorem state_test (A : Fin 6 → ℝ≥0∞) : TestProfile (state d A) := by
  constructor
  · intro i
    rw [slot_eq]
    split
    · exact (modal_test d .scalar).smooth i
    exact (angular_test d.profile.data (fun _ => ENNReal.toReal_nonneg) zero_lt_one).smooth i
  obtain ⟨R,_,h⟩ := piece_ball d.profile.data
  apply HasCompactSupport.intro (cylinder_compact R b.Rₘ)
  intro z n
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  by_contra y
  have v := h k z.2.1 z.1 z.2.2 (show modal d k z ≠ 0 from y)
  exact n ⟨mem_closedBall_zero_iff.mpr v.1,mem_univ _,mem_closedBall_zero_iff.mpr v.2⟩

theorem state_input (hL : b.Q ≤ L) (A : Fin 6 → ℝ≥0∞) : Input L (state d A) := by
  refine ⟨state_test d A,?_⟩
  obtain ⟨R,_,h⟩ := piece_ball d.profile.data
  intro z m
  by_contra j
  apply m
  refine Finset.sum_eq_zero (fun k _ => mul_eq_zero_of_right _ ?_)
  by_contra g
  exact j ((h k z.2.1 z.1 z.2.2 g).2.trans (margin hL))

theorem moving_input (hL : b.Q ≤ L) (h : ∀ i, 0 ≤ α i) (p : 0 ≤ s) : Input L (moving d α s) :=
  (state_real d h p) ▸ state_input d hL (realTime α s)

theorem sensors (hi : Rel.Collision.A+7000 ≤ F) (h : ∀ i, 0 ≤ α i) (p : 0 ≤ s) :
    let y := Sensors.radial _ b.box F hi
    ∀ᵐ z, Box y.v.M (atPoint (data (moving d α s)) z) ∧
      Ceiling Mild.fuels b.P.A (atPoint (data (moving d α s)) z) := by
  intro y
  have j : b.C*b.K ≤ b.P.A + 10*b.N :=
    b.compatible.1.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) b.compatible.2.2.2.2.2.2.1))
  obtain ⟨X,f,_,_,g⟩ := spin_box d.profile.data h p
  have m : data (moving d α s) = X := Lp.ext
    ((datum_ae (show MemLp (moving d α s) 1 Species.ν from
      (Lp.memLp X).ae_eq f)).trans f.symm)
  rw [m]
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top X,
    Measure.ae_ae_of_ae_prod g] with z i u
  constructor
  · filter_upwards [i,u] with y q w
    exact q.symm ▸ ⟨w.1,w.2.trans j⟩
  filter_upwards [i,u] with y q w _
  exact q.symm ▸ ⟨w.1,w.2.trans b.compatible.1⟩

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
