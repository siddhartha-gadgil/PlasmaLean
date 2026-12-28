/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockProtected

/-! # First exits across an interval of recorded labels -/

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

namespace Device
open Gross.Clock Gross.Cone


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

variable {frac joules : ℝ}


variable {u : Space} {w h l ρ : ℝ}

/-- For any recorded ball the rate is three times the distance traveled
in ten seconds at light speed divided by its radius in metres. -/
theorem Record.ball_exits (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U)
    (j : ρ ∈ Ioc (0:ℝ) (SI.light*Λ*w)) :
    let D := SI.light*Λ
    let A := ball (D • u) ρ
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧
      Protection p.E r.system r.input.state.signals (p.U q) (3*(SI.light*10)/ρ) := by
  intro D A q
  obtain ⟨t,g,k⟩ := rec.si_ball a m j
  refine ⟨t,g,?_⟩
  rw [show p.U q = A from g]
  exact rec.first_exits (subset_closure.trans k) (Gross.ball_thin _ j.1)

/-- A common fractional bound holds for the entire band, for every
active time slice and every measurable cohort of births. -/
theorem Record.round_exits (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U)
    (pl : 0 < l) (j : h ∈ Icc l w) (pf : 0 < frac) (big : 30/(frac*l) ≤ Λ) :
    let D := SI.light*Λ
    let A := Gross.region (ball u h) D
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧ Protection p.E r.system r.input.state.signals (p.U q) frac := by
  intro D A q
  obtain ⟨t,g,k⟩ := rec.round_exposure a m pl j pf big
  refine ⟨t,g,rec.first_exits ?_ k.thin⟩
  rw [show p.U q = A from g]
  exact (image_mono subset_closure).trans
    (rec.round_cut a m (show h ∈ Ioc (0:ℝ) w from ⟨pl.trans_le j.1,j.2⟩)).2.2

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
