/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnContact
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveClearing

/-! # Simultaneous fixed-launch gain, first contacts and dynamic wave limit -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint

/-- All readings are from one pulse. The initial criterion counts the
whole launch stock and credits no yield in the correction region. The
time-dependent Maxwell state tends to free propagation. -/
theorem fixed_gain (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pw : 0 < w) :
    ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    MeasurableSet W → Surplus d y →
    ∀ δ > (0 : ℝ), ∀ l ≥ (1 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ K ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ α : Fin 6 → ℝ in atTop,
    ∃ r : Physical d L hi α K, Contact r δ l ∧
      Stability.Absorbed Λ r.cells (Stability.released v.v Λ v.a.p b.P r.cells 10) ∧
      16.398 < 17589 * Fusion.keV *
        (10^20 * (SI.light*Λ)^3 * Stability.released v.v Λ v.a.p b.P r.cells 10) /
        (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z) ∧
      (∫ t in (0:ℝ)..10, ‖r.evolution.J t‖) ≤ η ∧
      ∀ t ∈ Icc (0:ℝ) 10, Wave.Approx r t η ∧
        ∀ D ⊆ Wave.cleared d t, Wave.Quiet r D t η := by
  obtain ⟨L₀,o,h⟩ := fixed_chamber b pw
  refine ⟨L₀,o,?_⟩
  intro L z F f hi Λ W S d mw p δ n l a m
  have g := h L z F f hi d
  obtain ⟨K,k,j⟩ := g.contact n a m
  refine ⟨K,k,?_⟩
  intro η e
  filter_upwards [j,g.gain cover f mw p,Wave.current_small g e,Wave.clearing g e]
    with α w y c u
  obtain ⟨r,v⟩ := w
  exact ⟨r,v,(y r).1,(y r).2,c r,u r⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
