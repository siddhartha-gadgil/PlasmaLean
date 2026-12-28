/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionRecorded

/-! # Common finite-pulse scenarios with relative conduction control -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

variable {τ b c ε h η U δ Λ e m z f frac joules gap : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ}

/-- At fixed permittivity, a prescribed fraction of the linked winding
current can be enforced on all settings at one and the same physical
size. The fraction concerns absolute conduction averaged in the band
at each time, and over the pulse at one cut. The net transport and
population tolerances remain freely selectable after fixing the device. -/
def Synchronized (d : Device τ b) (h U ε η : ℝ) : Prop :=
  let I := Icc (52000:ℝ) 52002
  ∃ x : ∀ c : I, Zone d.a c.val 1, ∃ y : ∀ c : I, Zone d.a c.val 0.9,
    (∀ c, Homogeneous (x c) ∧ Homogeneous (y c) ∧
      Reacting (x c) (y c) pulsePermeability d.v d.H) ∧
    (∀ c, LaunchJumps (x c) (y c) ε d.v d.H ∧
      d.RobustOperation (x c) (y c) ε d.markedCuts) ∧
    ∀ (ι : Type) [Finite ι] (w : ι → I) (α : ι → Fin 6 → ℝ), (∀ i j, 0 ≤ α i j) →
      ∀ e m z f frac joules gap : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
        0 < frac → 0 < joules → 0 < gap →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
        RelativeDesign d h ε η Λ ∧ PopulationAt d.v U Λ ∧ U/(SI.light*Λ) < gap ∧
        ∀ i, d.NetReadyFor (x (w i)) (y (w i)) ε (α i) e m z f frac joules δ Λ ∧
          RecordedAt d (x (w i)) (y (w i)) ε (α i) e m z f frac joules gap h η δ Λ

theorem synchronized (he : 0 < ε) (net : d.NetScenarios)
    (p : ∀ᶠ Λ : ℝ in atTop, PopulationAt d.v U Λ)
    (q : ∀ᶠ Λ : ℝ in atTop, RelativeDesign d h ε η Λ) : Synchronized d h U ε η := by
  obtain ⟨x,y,k,s⟩ := net
  obtain ⟨op,test⟩ := s ε he
  refine ⟨x,y,k,op,?_⟩
  intro ι _ w α pos e m z f frac joules gap pe pm pz pf pn pj pg
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small : ∀ᶠ Λ : ℝ in atTop, U/(SI.light*Λ) < gap :=
    ((tendsto_const_nhds (x:=U)).div_atTop scales).eventually (gt_mem_nhds pg)
  filter_upwards [test ι w α pos e m z f frac joules pe pm pz pf pn pj] with δ hδ
  filter_upwards [hδ,p,q,small] with Λ obs pop design low
  exact ⟨design,pop,low,fun i => ⟨obs i,recorded_at (obs i) (pos i) design pop low⟩⟩

end Conduction

/-- The same selected device has all the measured finite-pulse properties.
The half-width and population constant are chosen before the requested
relative tolerance. The device can depend on it. Dilation alone is used
only after the winding and the fixed-wall reference are chosen. -/
theorem ten_second_conduction (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (h U : ℝ), 0 < h ∧ 0 < U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ A : ℝ, ∃ d : Device τ b,
        d.a = a ∧ A < d.l ∧ CompleteWall d.a pulsePermeability b d.v d.H ∧
        d.TenSeconds ∧ d.RobustBurn ∧ d.Scenarios ∧ d.NetScenarios ∧
        Conduction.UniformPopulation d.v ∧
        (∀ Λ ≥ (26:ℝ), Conduction.PopulationAt d.v U Λ) ∧
        (∀ᶠ Λ : ℝ in atTop, Conduction.RelativeDesign d h ε η Λ) ∧
        Conduction.Synchronized d h U ε η := by
  obtain ⟨a,h,U,ph,pu,get⟩ := Conduction.common_constants pt pb
  refine ⟨a,h,U,ph,pu,?_⟩
  intro ε η he pη A
  obtain ⟨d,ea,full,big,pop,design⟩ := get ε η he pη A
  have burn : d.RobustBurn := d.robust_burn full
  have s := d.scenarios burn
  have n := s.with_transport d
  have p : ∀ᶠ Λ : ℝ in atTop, Conduction.PopulationAt d.v U Λ :=
    (eventually_ge_atTop 26).mono pop
  exact ⟨d,ea,big,full,d.ten_seconds,burn,s,n,Conduction.population_of_eventually pu p,
    pop,design,Conduction.synchronized he n p design⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
