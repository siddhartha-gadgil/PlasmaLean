/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossPath

/-! # Exposure of the two marked cells on the recorded trajectory -/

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


def ExitSize (d : Device τ b) (frac Λ : ℝ) : Prop :=
  Gross.Thin (Gross.region (core d.pair.R d.pair.z) (SI.light*Λ)) frac ∧
  Gross.Thin (Gross.region (core d.pair.S d.pair.w) (SI.light*Λ)) frac

theorem exit_size (d : Device τ b) (pn : 0 < frac) :
    ∀ᶠ Λ : ℝ in atTop, d.ExitSize frac Λ := by
  have e : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  obtain ⟨px,xy,_⟩ := d.markers.growth (regular_core d.v.dom.inner d.v.dom.ci)
  exact e.eventually ((Gross.small_risk d.markers.reg₁ px pn).and
    (Gross.small_risk d.markers.reg₂ (px.trans xy) pn))

theorem Record.exposure (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.ExitSize frac Λ) :
    let D := SI.light*Λ
    Gross.Exposure r.input.state.signals r.phase (Gross.region (core d.pair.R d.pair.z) D) frac ∧
    Gross.Exposure r.input.state.signals r.phase (Gross.region (core d.pair.S d.pair.w) D) frac := by
  have big := subset_closure.trans rec.protected_core.clear.2.2
  have sub := (image_mono (subset_closure.trans d.markers.nested)).trans big
  have pl := rec.protected_core.positive
  exact ⟨Gross.exposure r pl sub a.1,Gross.exposure r pl big a.2⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
