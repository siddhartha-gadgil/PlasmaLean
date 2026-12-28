/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRefine

/-! # Convergence for tests measurable in all marks and continuous only at the true velocity -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D : Set Space} {i : Fin 4} {y : SI.System W} {h : Space → ℝ}
variable {T : ℕ → Finset Space} {d : ℕ → ℝ} {g : ℕ → Space → Space → ℝ}
variable {a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j)}
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Sample → Route (T j)}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The test can distinguish arbitrary Borel events in position, time,
species and momentum. Only continuity in the last variable at the
measured velocity is used. -/
theorem Refinement.tests (r : Refinement h a P f)
    {F : Comparison → G} (m : StronglyMeasurable F)
    {B : Event × Mark → ℝ} (s : Integrable B (phaseLaw D (cloud y i h)))
    (u : ∀ z v, ‖F ((z.1,v),z)‖ ≤ B z)
    (c : ∀ᵐ z ∂phaseLaw D (cloud y i h),
      ContinuousAt (fun v => F ((z.1,v),z)) (transportVelocity z.2)) :
    Tendsto (fun j => ∫ z, F z ∂comparison (a j) (P j)) atTop
      (𝓝 (∫ z, F (actual z,z) ∂phaseLaw D (cloud y i h))) := by
  have proj := (r.laws 0).projects
  rw [Measure.fst] at proj
  have b : Integrable (fun z : Sample => B z.1) (source D y i h) :=
    (proj.symm ▸ s : Integrable B ((source D y i h).map Prod.fst)).comp_measurable measurable_fst
  have j (n : ℕ) : Measurable (fun z : Sample => (derivativePoint (f n) z,z.1)) :=
    (r.laws n).derivative_meas.prodMk measurable_fst
  have e (n : ℕ) : (∫ z, F z ∂comparison (a n) (P n)) =
      (∫ z, F (derivativePoint (f n) z,z.1) ∂source D y i h) := by
    rw [← (r.laws n).comparison_law,integral_map (j n).aemeasurable m.aestronglyMeasurable]
  have v : (∫ z, F (actual z,z) ∂phaseLaw D (cloud y i h)) =
      (∫ z, F (actual z.1,z.1) ∂source D y i h) := by
    rw [← proj]
    exact integral_map measurable_fst.aemeasurable
      (m.comp_measurable (actual_meas.prodMk measurable_id)).aestronglyMeasurable
  simp_rw [e,v]
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (m.comp_measurable (j n)).aestronglyMeasurable) b (fun n =>
      ae_of_all _ (fun z => u z.1 (atVelocity (f n) z)))
  rw [← proj] at c
  filter_upwards [r.simultaneous,ae_of_ae_map measurable_fst.aemeasurable c] with z w e
  exact e.tendsto.comp w.2

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
