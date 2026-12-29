/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxOnset
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteSample

/-! # Sign and size of launch transfers for one and the same physical pulse -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c a : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    (s : Dilute.Sample d x y a α draw)

/-- The six right derivatives and both strict charge and kinetic
energy inequalities hold for this pulse. The time window is existential,
may depend on the pulse, and is inside its physical duration. -/
theorem sample (ha : 0 < a) (n : ∀ i, 0 ≤ α i) :
    let k := a^2
    let m := SI.light*s.Λ
    let I := firstBody d m
    let O := secondBody d m
    let X := m^2*(innerFace d).area
    let Y := m^2*(outerFace d).area
    FaceLaw s.run k X 0.1 I ∧ FaceLaw s.run k Y 0.9 O ∧
    ∃ T ∈ Ioc (0:ℝ) (k*10), ∀ t ∈ Ioc (0:ℝ) T,
      Onset s.run k X 0.1 (3.1*10^7) I t ∧ Onset s.run k Y 0.9 (2.8*10^8) O t := by
  intro k m I O X Y
  have q : 0 < k := pow_pos ha _
  obtain ⟨i,o⟩ := both_faces s.run s.plan s.record.protected_core.positive q n
  obtain ⟨u,v⟩ := inward x d.sharp q
  have y := (i.onset q (by norm_num) u).and (o.onset q (by norm_num) v)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) (k*10) := Ioc_mem_nhdsGT (by positivity)
  obtain ⟨T,hT,e⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.and y)
  exact ⟨i,o,T,(e (right_mem_Ioc.mpr hT)).1,fun _ r => (e r).2⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
