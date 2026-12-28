/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinCost

/-! # Both marginals on one fixed spacetime and mark space -/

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
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

/-- The two marginals retain their common spacetime coordinate. -/
abbrev Comparison := (Event × Space) × (Event × Mark)

def compareAt (z : Pair S) : Comparison := (velocityAt trace z.1,phasePoint z)

def comparison (a : ∀ v : S, Segments D y i (g v) v δ) (P : Measure (Route S)) :=
  (coupled a P).map compareAt

def error (z : Comparison) := ‖transportVelocity z.2.2 - z.1.2‖

theorem error_meas : Measurable error :=
  ((measurable_transportVelocity.comp measurable_snd.snd).sub measurable_fst.snd).norm

theorem compareAt_meas : Measurable (compareAt (S:=S)) :=
  (trace_observable.joint.comp measurable_fst).prodMk phasePoint_meas

theorem Complete.left_marginal (q : Complete h a P) :
    (comparison a P).fst = velocities P first last trace := by
  unfold comparison
  have b := Measure.fst_map_prodMk (μ:=coupled a P)
    (trace_observable.joint.comp measurable_fst) phasePoint_meas
  rw [← Measure.map_map trace_observable.joint measurable_fst,← Measure.fst,q.living] at b
  exact b

theorem Complete.right_marginal (q : Complete h a P) :
    (comparison a P).snd = phaseLaw D (cloud y i h) :=
  (Measure.snd_map_prodMk (trace_observable.joint.comp measurable_fst) phasePoint_meas).trans q.phase

theorem Complete.support (q : Complete h a P) :
    ∀ᵐ z ∂comparison a P, z.1.1 = z.2.1 ∧ error z ≤ 2*δ := by
  have m : MeasurableSet {z : Comparison | z.1.1 = z.2.1 ∧ error z ≤ 2*δ} :=
    (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
      (measurableSet_le error_meas measurable_const)
  apply (ae_map_iff compareAt_meas.aemeasurable m).mpr
  exact q.accuracy.mono fun _ b => ⟨rfl,b⟩

theorem Complete.comparison_cost (q : Complete h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    (∫ z, error z^2 ∂comparison a P) = Windows.microscopic D y i h - pathAction P := by
  rw [comparison,integral_map compareAt_meas.aemeasurable
    (error_meas.pow_const 2).aestronglyMeasurable]
  exact q.variance l b n

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
