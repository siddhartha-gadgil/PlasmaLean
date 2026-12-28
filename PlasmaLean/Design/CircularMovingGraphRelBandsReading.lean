/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsDouble
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakCurrent

/-! # The absolute current restricted to its two physical layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


def sheetReading (t : ℝ) := (collar w.v Λ 13).indicator (observation r t)

theorem sheet_reading (he : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    sheetReading r t =ᵐ[volume] observation r t := by
  filter_upwards [density_off r ht] with x h
  unfold sheetReading
  by_cases hx : x ∈ collar w.v Λ 13
  · exact indicator_of_mem hx _
  rw [indicator_of_notMem hx,observation_eq r he,h hx]
  simp

theorem sheet_meas (he : 0 < ε) (pl : 0 < Λ) :
    Measurable (Function.uncurry (sheetReading r)) :=
  (observation_meas r he).indicator
    ((collar_compact w.v pl 13).measurableSet.preimage measurable_snd)

theorem sheet_nonneg (t : ℝ) (x : Space) : 0 ≤ sheetReading r t x :=
  Set.indicator_nonneg (fun _ _ => abs_nonneg _) _

theorem sheet_int (he : 0 < ε) (pl : 0 < Λ) (J : Set Space) :
    Integrable (Function.uncurry (sheetReading r))
      ((volume.restrict (Ioc 0 10)).prod (volume.restrict J)) := by
  let U := collar w.v Λ 13
  have c := collar_compact w.v pl 13
  let f := U.indicator (fun _ => absoluteCeiling ε par N L)
  have i : Integrable f :=
    (integrable_indicator_iff c.measurableSet).mpr (integrableOn_const c.measure_ne_top)
  have g : Integrable (fun y : ℝ × Space => f y.2)
      ((volume.restrict (Ioc 0 10)).prod (volume.restrict J)) := by
    have m : Measurable (fun y : ℝ × Space => f y.2) :=
      (measurable_const.indicator c.measurableSet).comp measurable_snd
    rw [integrable_prod_iff m.aestronglyMeasurable]
    exact ⟨ae_of_all _ fun _ => i.restrict,integrable_const (∫ x in J, ‖f x‖)⟩
  refine g.mono' (sheet_meas r he pl).aestronglyMeasurable (ae_of_all _ ?_)
  rintro ⟨t,x⟩
  change ‖sheetReading r t x‖ ≤ f x
  rw [Real.norm_of_nonneg (sheet_nonneg r t x)]
  unfold sheetReading f U
  by_cases hx : x ∈ collar w.v Λ 13
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact observation_le r he t x
  rw [indicator_of_notMem hx,indicator_of_notMem hx]
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
