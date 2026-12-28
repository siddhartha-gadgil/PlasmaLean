/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTorus

/-! # Two simultaneous absolute surface measurements on the recorded run -/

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


theorem Record.gross (rec : d.Record p o draw E₀ B₀ Z F r) :
    Gross.Torus x d.pair.R d.pair.z r.system r.input.state.signals (SI.light*Λ) ∧
    Gross.Torus x d.pair.S d.pair.w r.system r.input.state.signals (SI.light*Λ) := by
  have m := d.markers
  obtain ⟨px,xy,_⟩ := m.growth (regular_core d.v.dom.inner d.v.dom.ci)
  obtain ⟨a,b,f⟩ := rec.protected_core.clear
  have y := subset_closure.trans f
  have z := (image_mono (subset_closure.trans m.nested)).trans y
  have pl := rec.protected_core.positive
  exact ⟨Gross.torus r d.pair.one.emb pl px a z,
    Gross.torus r d.pair.two.emb pl (px.trans xy) b y⟩

/-- These size conditions involve only the initial choice of the
homogeneous core solution and the two marked reference surfaces. -/
def GrossSize (d : Device τ b) (x : Zone d.a c 1) (frac joules Λ : ℝ) : Prop :=
  Gross.Small x d.pair.R d.pair.z (SI.light*Λ) frac joules ∧
  Gross.Small x d.pair.S d.pair.w (SI.light*Λ) frac joules

theorem gross_size (d : Device τ b) (x : Zone d.a c 1) (pn : 0 < frac) (pj : 0 < joules) :
    ∀ᶠ Λ : ℝ in atTop, d.GrossSize x frac joules Λ := by
  have e : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  exact e.eventually ((Gross.small x d.pair.R d.pair.z pn pj).and
    (Gross.small x d.pair.S d.pair.w pn pj))

/-- Physical angular cells in the same history. These two inequalities
count transport in both directions, summed in absolute value before
momentum integration. No stochastic particle paths are used. -/
theorem Record.gross_limited (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.GrossSize x frac joules Λ) :
    let D := SI.light*Λ
    Gross.Limited x (torusMap (D • d.pair.R) (D • d.pair.z))
      (Gross.region (core d.pair.R d.pair.z) D) r.input.state.signals frac joules ∧
    Gross.Limited x (torusMap (D • d.pair.S) (D • d.pair.w))
      (Gross.region (core d.pair.S d.pair.w) D) r.input.state.signals frac joules :=
  ⟨rec.gross.1.limited d.pair.one.emb a.1,rec.gross.2.limited d.pair.two.emb a.2⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
