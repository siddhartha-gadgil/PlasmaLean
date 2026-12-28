/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockCompensation

/-! # Measured radiation budgets for both preparations on every heated cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup


open Conduction
variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    {D : Set Space}

open Grey

/-- For the two launch choices, all six populations, all reaction
events, the free–free channel and the (unadjusted) controlled heat
extraction are read off the same measured trajectory. The SI conversion
uses the exact central mass defect. Each formula is in joules. -/
theorem both_launches {ρ χ M : ℝ} {G : Space → ℝ}
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Retain.I)
    {B : Set Space} {lo hi : ℝ}
    (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let m := medium x.control pχ env.continuous
    let q := Grey.source x.control χ 0
    let D := p.U u ∩ axisTube (ρ/2) Λ
    let energy := fun b => 10^20 * Fusion.keV *
      (readout r.cells d.a.p P m D q b t + volume.real D * (50 - x.thermal 0))
    let count := 10^20 * cumulative r.cells (Operation.events d.a.p P) D t
    let stock := 10^20 * Fusion.keV * (volume.real D * 50) + Rel.Q * Fusion.keV * count
    energy q = stock + 10^20 * Fusion.keV * (volume.real D * q) ∧
    energy 0 = stock + (Booster.aux env pχ x.control p.U u).total t := by
  intro m q D energy count stock
  have md : MeasurableSet D :=
    (p.labels.cuts.reg u hu).op.measurableSet.inter env.cone.inner.op.measurableSet
  have bd : Bornology.IsBounded D := (Booster.bounded env.cone.inner).subset inter_subset_right
  have g := observed_balance r env.cone.inner.scale
    (inter_subset_right.trans env.cone.inner.quiet) hc hq md bd ht m q
  unfold energy stock count
  rw [g q,g 0,compensation bd ht m q,Booster.aux,Booster.total _ _ _ _ ht.1]
  simp only [lossChange,sub_self,add_zero]
  unfold D m q
  constructor <;> ring

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
