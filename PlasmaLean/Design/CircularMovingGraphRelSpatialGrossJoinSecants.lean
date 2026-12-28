/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSpans

/-! # The marked velocity distribution is a limit of two-position measurements at every time -/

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
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Frame → Route (T j)}
variable {t : ℝ} {r : ℕ → ℝ}

/-- Every time, including the endpoints, has the true conditional velocity
law as a limit of position-only samples on the actual living histories.
The test may impose an arbitrary Borel spatial mask. -/
theorem Timed.converges (w : Timed h a P t f r) (k : Tendsto d atTop (𝓝 0))
    {s u : ℕ → ℝ} (l : Spans t r s u)
    {F : Space × Space → ℝ} (m : Measurable F) {B : ℝ} (b : ∀ p, |F p| ≤ B)
    (c : ∀ x, Continuous (fun v => F (x,v))) :
    Tendsto (fun j => ∫ p, F p ∂chordLaw (P j) t (s j) (u j)) atTop
      (𝓝 (∫ p, F p ∂velocityLaw D y i h t)) := by
  let := (w.laws 0).finite
  let point (j : ℕ) := chordPoint t (s j) (u j) ∘ f j
  have j (n : ℕ) : Measurable (point n) := (chordPoint_meas _ _ _).comp (w.laws n).joint
  have e (n : ℕ) : (∫ p, F p ∂chordLaw (P n) t (s n) (u n)) =
      (∫ z, F (point n z) ∂frame D y i h t) := by
    rw [chordLaw,← (w.laws n).living,
      Measure.map_map (chordPoint_meas _ _ _) (w.laws n).joint]
    exact integral_map (j n).aemeasurable m.aestronglyMeasurable
  have v : (∫ p, F p ∂velocityLaw D y i h t) =
      (∫ z, F (physical z.1) ∂frame D y i h t) := by
    rw [velocityLaw,← (w.laws 0).projects,Measure.fst,Measure.map_map physical_meas measurable_fst]
    exact integral_map (physical_meas.comp measurable_fst).aemeasurable m.aestronglyMeasurable
  simp_rw [e,v]
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (m.comp (j n)).aestronglyMeasurable) (integrable_const B)
  · exact fun n => ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact b _)
  filter_upwards [w.simultaneous,w.secants k] with z p y
  have a := (c z.1.1).continuousAt.tendsto.comp (y s u l)
  apply a.congr'
  exact Eventually.of_forall fun n => by
    change F (z.1.1,chord (f n z) (s n) (u n)) = F (trace (f n z) t,chord (f n z) (s n) (u n))
    rw [(p.1 n).1]

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
