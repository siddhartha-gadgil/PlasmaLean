/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueSignal

/-! # Spatially resolved fusion and fast-helium power at each time -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

theorem Near.events {r : Physical d L hi α K} (n : Near r Y t η)
    (h : Chamber d L hi) (j : Isotropic d L hi Y)
    (g : Radials b y L hi) (mw : MeasurableSet W) (ht : t ∈ Icc 0 10)
    (s : U ⊆ (expand Λ W)ᶜ) :
    |Stability.count v.a.p b.P r.cells U t - referenceRate x y Λ U t| ≤
      responseCost b Λ L (Stability.cost (gate b hi) v.a.p b.P 1) * η := by
  have o := n.signal h j g mw ht (event_blind _ _ _)
    (Stability.reading_lip (observable_one b.P) (gate b hi) v.a.p)
    (by rw [Stability.reading_eq (vacuum_covered g),gate_zero,zero_mul]) s
  have c (z) : Operation.Covered b.P (gate b hi) L (r.cells t z) :=
    Stability.covered g.cfg ⟨r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩
  simp only [fun k => Stability.reading_eq (c k) v.a.p 1,
    fun k => Stability.reading_eq (g.sharp_covered ht Λ k) v.a.p 1] at o
  change |Stability.count v.a.p b.P r.cells U t -
    ∫ z in U, Operation.events v.a.p b.P (sharpCells x y Λ t z)| ≤ _ at o
  rw [Sharp.cut x y (Operation.events v.a.p b.P) t d.length (events_zero _ _) U,
    Operation.reference_events (inventory x) g.cfg.hc g.cfg.hq ht,
    Operation.reference_events (inventory y) g.cfg.hc g.cfg.hq ht,smul_eq_mul,smul_eq_mul,
    one_mul] at o
  exact o

theorem Near.deposit {r : Physical d L hi α K} (n : Near r Y t η)
    (h : Chamber d L hi) (j : Isotropic d L hi Y)
    (g : Radials b y L hi) (mw : MeasurableSet W) (ht : t ∈ Icc 0 10)
    (s : U ⊆ (expand Λ W)ᶜ) :
    |alphaRate v.a.p r.cells U t - referenceAlpha x y Λ U t| ≤
      responseCost b Λ L (Stability.alphaCost (gate b hi) v.a.p) * η := by
  have o := n.signal h j g mw ht (power_blind _ _)
    (Stability.gatedAlpha_lip (gate b hi) v.a.p)
    (by rw [Stability.gatedAlpha_eq (vacuum_covered g),deposit_zero]) s
  have c (z) : Operation.Covered b.P (gate b hi) L (r.cells t z) :=
    Stability.covered g.cfg ⟨r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩
  simp only [fun k => Stability.gatedAlpha_eq (c k) v.a.p,
    fun k => Stability.gatedAlpha_eq (g.sharp_covered ht Λ k) v.a.p] at o
  rw [Sharp.cut x y (Operation.deposit v.a.p) t d.length (deposit_zero _) U,
    Operation.reference_alpha (inventory x) ht,
    Operation.reference_alpha (inventory y) ht,smul_eq_mul,smul_eq_mul,one_mul] at o
  exact o

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
