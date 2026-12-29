/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxTails

/-! # Velocity observables at the full kinetic support -/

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
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)


theorem velocity_finite (i : Fin 6) (E : Space) (v : Cell) :
    Integrable (fun p => v (i,p) * velocity (masses i) E p) := by
  have a := Measure.ae_count_iff.mp (L1.integrable_coeFn v).prod_right_ae i
  have c : Continuous (velocity (masses i) E) :=
    (continuous_V (masses_pos _)).inner continuous_const
  exact a.mul_bdd c.aestronglyMeasurable
    (ae_of_all _ fun p => (show ‖velocity (masses i) E p‖ ≤ ‖E‖ from
      velocity_bound (masses_pos i) E p))

theorem velocity_integrable (q : Probe a B) (ka : HasCompactSupport a)
    (i : Fin 6) (E : Space) (t : ℝ) :
    Integrable (fun z => a z * sample i (velocity (masses i) E) (r.cells t z)) := by
  let u := velocity (masses i) E
  let p := place i u
  have c : Continuous u := (continuous_V (masses_pos i)).inner continuous_const
  have k (y : Species.Momentum) : ‖p y‖ ≤ ‖E‖ := by
    unfold p place
    split
    · exact velocity_bound (masses_pos i) _ _
    rw [norm_zero]
    exact norm_nonneg _
  have e : sample i u = integralTest p := funext fun v => (placed v i u).symm
  have m := (integralTest_lip (place_meas c.measurable i) (norm_nonneg E) k).continuous
  have b : StronglyMeasurable (r.cells t) :=
    r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id)
  simp only [show velocity (masses i) E = u from rfl,e]
  exact (q.smooth.continuous.integrable_of_hasCompactSupport ka).mul_bdd
    (m.comp_stronglyMeasurable b).aestronglyMeasurable
    (ae_of_all _ fun z => integralTest_bound (φ:=p) (r.traces.box t z)
      (r.traces.support t z) (fun y _ => k y))

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
