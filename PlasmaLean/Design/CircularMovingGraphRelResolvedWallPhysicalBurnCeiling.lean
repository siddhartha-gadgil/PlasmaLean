/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnRate

/-! # Two independent event ceilings bound the initial layer -/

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
open Stability (AtTime CellsClose homogeneous slabMeasure homogeneous_lp)
variable {Y : ℝ → RelJump.Square} {D : Set Space} {t B : ℝ}
    {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}
variable {A R n : ℝ} {z : Zone v.a c n} {s : ℝ} {U : Set Space}

theorem rate_coarse (r : Physical d L hi α K)
    (cfg : Settings (gate b hi) b.P A R L c) (cov : (inventory z).Cover A R)
    (fd : volume D ≠ ⊤) (ht : t ∈ Icc 0 10) (sub : U ⊆ D) :
    |Stability.count v.a.p b.P r.cells U t -
      volume.real U * (n * (Rel.Kernel.rates z.fit v.a.ht z.d).rate t)| ≤
      volume.real D * b.P.rate := by
  rw [← Operation.reference_events (inventory z) cfg.hc cfg.hq ht]
  have e := Stability.reference cfg cov ht
  have j : Packed b.P (b.P.A+10*b.N) L ((inventory z).cell t) :=
    ⟨b.box,radial_box cfg cov t ht,e.fuel,e.support⟩
  have f := Operation.event_bound v.a.p j
  have k := ne_top_of_le_ne_top fd (measure_mono sub)
  let u := fun y => Operation.events v.a.p b.P (r.cells t y)
  have a (y : Space) : u y ∈ Icc 0 b.P.rate :=
    Operation.event_bound v.a.p (r.packed_cells.packed t y)
  have p := (Stability.count_int (b:=v.a.p) r.packed_cells k ht).2 t
  have xu : 0 ≤ Stability.count v.a.p b.P r.cells U t :=
    integral_nonneg fun y => (a y).1
  have l : Stability.count v.a.p b.P r.cells U t ≤ volume.real U * b.P.rate := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono p (integrableOn_const k) fun y => (a y).2
  have o := mul_le_mul_of_nonneg_right (measureReal_mono sub fd) (f.1.trans f.2)
  have n := mul_nonneg (measureReal_nonneg (μ:=volume) (s:=U)) f.1
  have m := mul_le_mul_of_nonneg_left f.2 (measureReal_nonneg (μ:=volume) (s:=U))
  exact abs_le.mpr ⟨by linarith only [m,xu,o], by linarith only [l,n,o]⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
