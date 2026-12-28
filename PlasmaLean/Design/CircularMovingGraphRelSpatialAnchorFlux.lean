/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCoreFlow

/-! # The two marked magnetic cells and every smaller cut have no net transport -/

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

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}


variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

/-- All positive cuts up to and including the larger marked cell have
exact signed balances. In particular the two current-free magnetic tori
are both tested. This statement does not count individual crossings. -/
theorem Record.marked_flow (rec : d.Record p o draw E₀ B₀ Z F r)
    (g : d.markedCuts Λ p.E p.U) :
    let D := SI.light*Λ
    let X := (fun z : Space => D • z) '' core d.pair.R d.pair.z
    let Y := (fun z : Space => D • z) '' core d.pair.S d.pair.w
    let u := volume.real X / volume.real p.E
    let w := volume.real Y / volume.real p.E
    0 < u ∧ u < w ∧ w ≤ 1 ∧ p.U u = X ∧ p.U w = Y ∧
      Still X r.input.state.signals (o.history r) u ∧
      Still Y r.input.state.signals (o.history r) w ∧
      ∀ v ∈ Ioc (0:ℝ) w, Still (p.U v) r.input.state.signals (o.history r) v := by
  intro D X Y u w
  unfold markedCuts at g
  dsimp only at g
  obtain ⟨hu,hw,lt,_⟩ := g.radii p.labels.cuts
  have sub : p.U w ⊆ quietCore d.v D := by
    rw [show p.U w = Y from g.second]
    exact subset_closure.trans rec.protected_core.clear.2.2
  have z (v : ℝ) (hv : v ∈ Ioc (0:ℝ) w) :
      Still (p.U v) r.input.state.signals (o.history r) v := by
    have h : v ∈ Ioc (0:ℝ) 1 := ⟨hv.1,hv.2.trans hw.2⟩
    exact rec.still h ((p.labels.cuts.mono (Ioc_subset_Icc_self h)
      (Ioc_subset_Icc_self hw) hv.2).trans sub)
  refine ⟨hu.1,lt,hw.2,g.first,g.second,?_,?_,z⟩
  · rw [← show p.U u = X from g.first]
    exact z u ⟨hu.1,lt.le⟩
  rw [← show p.U w = Y from g.second]
  exact z w ⟨hw.1,le_rfl⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
