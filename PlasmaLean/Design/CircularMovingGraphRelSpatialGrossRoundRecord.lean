/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundSurvey

/-! # A whole band of gross transport bounds on one measured schedule -/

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


variable {u : Space} {w h : ℝ}

theorem Record.round_cut (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U) (j : h ∈ Ioc (0:ℝ) w) :
    let D := SI.light*Λ
    let A := Gross.region (ball u h) D
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧
      Gross.region (closure (ball u h)) D ⊆ quietCore d.v D := by
  intro D A q
  have pd : 0 < D := mul_pos light_pos rec.protected_core.positive
  have eq : A = ball (D • u) (D*h) := by
    unfold A
    rw [Gross.region,Dilation.scaled_region pd,Gross.scale_ball pd]
  have h0 := mul_pos pd j.1
  have ac := (m.1.radii p.labels.cuts).1
  have k : closure (ball u h) ⊆ core d.pair.R d.pair.z :=
    (closure_minimal ((ball_subset_ball j.2).trans ball_subset_closedBall)
      isClosed_closedBall).trans a.closed
  have z := (image_mono (f:=fun v : Space => D • v) (k.trans
    (subset_closure.trans d.markers.nested))).trans
      (subset_closure.trans rec.protected_core.clear.2.2)
  refine ⟨⟨?_,?_⟩,?_,z⟩
  · exact div_pos (by rw [eq]; exact Gross.ball_volume_pos _ h0) p.labels.cuts.geometry.pos
  · have qx := (d.markers.reg₁.bd.isCompact_closure.image
      (show Continuous (fun v : Space => D • v) by fun_prop)).isBounded.subset
      (image_mono subset_closure)
    exact (div_le_div_of_nonneg_right (measureReal_mono
      (image_mono (subset_closure.trans k)) qx.measure_lt_top.ne) measureReal_nonneg).trans ac.2
  unfold q
  rw [eq]
  exact m.2 _ ⟨h0,mul_le_mul_of_nonneg_left j.2 pd.le⟩

/-- Uniform on every prescribed band of positive reference radii.
These are the actual labels in the same plan as the magnetic anchors. -/
theorem Record.round_limited (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U)
    {l : ℝ} (pl : 0 < l) (j : h ∈ Icc l w)
    (test : Gross.Uniform x (Gross.roundBound l) (SI.light*Λ) frac joules) :
    let D := SI.light*Λ
    let A := Gross.region (ball u h) D
    let q := volume.real A / volume.real p.E
    q ∈ Ioc (0:ℝ) 1 ∧ p.U q = A ∧
      Gross.Flat r.system (D • Gross.sphereChart u h) (Gross.phase x) ∧
      Gross.Exact x (Gross.sphereChart u h) (ball u h) r.input.state.signals D ∧
      Gross.Limited x (D • Gross.sphereChart u h) (p.U q) r.input.state.signals frac joules := by
  intro D A q
  have ph := pl.trans_le j.1
  obtain ⟨v,e,f⟩ := rec.round_cut a m (show h ∈ Ioc (0:ℝ) w from ⟨ph,j.2⟩)
  refine ⟨v,e,?_⟩
  rw [show p.U q = A from e]
  exact Gross.family x r rec.protected_core.positive test (Gross.ball_chart u pl j.1)
    ((Gross.sphere_range u ph).trans frontier_subset_closure) f

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
