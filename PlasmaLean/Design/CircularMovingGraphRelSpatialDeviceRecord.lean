/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceHeat

/-! # One observation of protected solutions with the heat and transport constraints -/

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


namespace Device

variable {tol : ℝ}

variable {τ b c ε : ℝ} (d : Device τ b)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}


variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}

/-- Every entry refers to this observation, history and run. The external
electrical draw is explicit. -/
structure Record (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol))
    (draw : ℝ≥0) (E₀ B₀ Z F : ℝ) (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol) : Prop where
  protected_core : d.Protected r
  solved : o.solves r
  charge : o.charge r = r.input.state.charge
  field : o.field r = r.system.E
  readings : p.Readings r (o.history r)
  matches_kinetics : o.kinetics.Matches (o.history r)
  performance : FinitePulsePerformance (Retain.spatialTarget p.labels.cuts.geometry) (o.history r)
  budgets : p.Budgets r o
  wall : r.Passive draw (o.history r)
  inventory : d.Heat r
  energy : Every.EnergyBalance d.a.p P r.cells (r.run.run 0).w (r.run.run 0).u₀
    (d.H ∘ Dilation.back Λ) r.run.J
  electromagnetic : r.FieldBound E₀ B₀
  pressure : r.PressureBound Z
  force : r.WeakForce F

/-- A common observer lifts the complete family without changing the kinetic cells. -/
theorem record_family (pl : 0 < Λ)
    (he : 0 < ε) (pos : ∀ i, 0 ≤ α i) (sep : WallSeparated d.v d.W Λ)
    (clear : d.pair.Clear (SI.light*Λ))
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ} (acc : p.Accurate d.sharp)
    (rep : ∀ {C' : ℝ} (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C' Λ tol),
      ∃ z : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol, z.Undisturbed ∧ z.run = r.run ∧ z.cells = r.cells)
    (bd : ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol), r.FieldBound E₀ B₀ ∧ r.PressureBound Z)
    (force : ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol), r.WeakForce F) :
    ∀ draw : ℝ≥0, ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
    ∀ {C' : ℝ} (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C' Λ tol),
      ∃ z : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol,
        z.run = r.run ∧ z.cells = r.cells ∧ d.Record p o draw E₀ B₀ Z F z := by
  intro draw
  have q := PulsePlan.Accurate.quantified (ha:=d.sharp) (p:=p) acc
    (p.serves_amplitude tol (v:=d.v) (H:=d.H) (ε:=ε) (P:=P) (P₀:=P₀) (R:=R) (N:=N)
      (Q:=Q) (L:=L) (s:=s) (rate:=fun i z => α i/z^3))
  obtain ⟨o,m⟩ := q (WallNetwork.uniform draw) (WallNetwork.safe draw)
  refine ⟨o,?_⟩
  intro D r
  obtain ⟨z,u,e,w⟩ := rep r
  obtain ⟨sol,ch,el,b,k,read⟩ := m z
  exact ⟨z,e,w,d.protection he pl u clear,sol,ch,el,b,k,b.passed.performance,
    b.budgets sol ch,b.passive read d.wall pl sep,d.heat pl sep pos,
    z.energy_balance d.field_continuous pos,(bd z).1,(bd z).2,force z⟩

/-- Measurement regions may be constrained in advance by a condition on the
plan. The observer is chosen once, prior to picking a trajectory. -/
def Observations (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ) (P : Parameters)
    (P₀ R N Q L : ℝ) (s : Sensors) (α : Fin 6 → ℝ) (B : Set Space)
    (lo hi C Λ E₀ B₀ Z F : ℝ) (good : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ → Prop) : Prop :=
  let Y := MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ
  0 < Λ ∧ d.pair.Clear (SI.light*Λ) ∧ WallSeparated d.v d.W Λ ∧ Nonempty Y ∧
  Function.Surjective (fun r : Y => r.run) ∧
  ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ, good p ∧
    ∀ draw : ℝ≥0, ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ),
    ∀ {C' : ℝ} (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C' Λ),
      ∃ z : Y, z.run = r.run ∧ z.cells = r.cells ∧ d.Record p o draw E₀ B₀ Z F z

theorem observe {B' : Set Space} {l' u' C' : ℝ}
    (he : 0 < ε) (pos : ∀ i, 0 ≤ α i) (sep : WallSeparated d.v d.W Λ)
    (clear : d.pair.Clear (SI.light*Λ))
    (trial : MeasuredAt d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W B' l' u' C' Λ)
    {good : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ → Prop}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ} (gp : good p) (acc : p.Accurate d.sharp)
    (rep : ∀ {C' : ℝ} (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C' Λ),
      ∃ z : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ, z.Undisturbed ∧ z.run = r.run ∧ z.cells = r.cells)
    (bd : ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ), r.FieldBound E₀ B₀ ∧ r.PressureBound Z)
    (force : ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ), r.WeakForce F) :
    d.Observations x y ε P P₀ R N Q L s α B lo hi C Λ E₀ B₀ Z F good := by
  obtain ⟨pl,_,⟨w⟩,onto,_⟩ := trial
  obtain ⟨z,_⟩ := rep w
  refine ⟨pl,clear,sep,⟨z⟩,?_,p,gp,?_⟩
  · intro u
    obtain ⟨w',eq⟩ := onto u
    obtain ⟨z',_,f,_⟩ := rep w'
    exact ⟨z',f.trans eq⟩
  exact d.record_family pl he pos sep clear acc rep bd force

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
