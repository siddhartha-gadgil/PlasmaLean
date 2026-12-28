/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossBallRisk
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTinyLabels

/-! # First-exit exposure on a continuum of measured positive labels -/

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


variable {u : Space} {w h l ρ : ℝ}

/-- The proportional exposure bound on any recorded ball, in metres.
The launch and later-birth conclusions concern the recorded Eulerian
densities. For any compatible path measure, apply
`Gross.Exposure.launch_exits` or `Gross.Exposure.birth_exits`. -/
theorem Record.ball_exposure (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U)
    (j : ρ ∈ Ioc (0:ℝ) (SI.light*Λ*w)) :
    let D := SI.light*Λ
    let A := ball (D • u) ρ
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧
      Gross.Exposure r.input.state.signals r.phase (p.U q) (3*(SI.light*10)/ρ) := by
  intro D A q
  obtain ⟨t,g,k⟩ := rec.si_ball a m j
  refine ⟨t,g,?_⟩
  rw [show p.U q = A from g]
  exact Gross.exposure r rec.protected_core.positive (subset_closure.trans k)
    (Gross.ball_thin _ j.1)

/-- A single explicit size threshold works for a whole reference band
and can be imposed alongside all eventual size statements. -/
theorem Record.round_exposure (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U)
    (pl : 0 < l) (j : h ∈ Icc l w) (pf : 0 < frac) (big : 30/(frac*l) ≤ Λ) :
    let D := SI.light*Λ
    let A := Gross.region (ball u h) D
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧ Gross.Exposure r.input.state.signals r.phase (p.U q) frac := by
  intro D A q
  have pΛ := rec.protected_core.positive
  have pd : 0 < D := mul_pos light_pos pΛ
  have ph := pl.trans_le j.1
  obtain ⟨t,g,k⟩ := rec.round_cut a m (show h ∈ Ioc (0:ℝ) w from ⟨ph,j.2⟩)
  refine ⟨t,g,?_⟩
  rw [show p.U q = A from g]
  apply Gross.exposure r pΛ ((image_mono subset_closure).trans k)
  change Gross.Thin (Gross.region (ball u h) D) frac
  rw [Gross.region,Dilation.scaled_region pd,Gross.scale_ball pd]
  apply (Gross.ball_thin _ (mul_pos pd ph)).mono
  apply (div_le_iff₀ (mul_pos pd ph)).mpr
  have z := ((div_le_iff₀ (mul_pos pf pl)).mp big).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j.1 pf.le) pΛ.le)
  unfold D
  linear_combination mul_le_mul_of_nonneg_left z light_pos.le

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
