/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinMoment
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The path derivative is the conditional mean of the coupled velocity -/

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

theorem Complete.speed (q : Complete h a P) :
    ∀ᵐ z ∂coupled a P, ‖pathSpeed trace z.1‖ ≤ SI.light := by
  let := q.finite
  have w : ∀ᵐ p ∂Action.population P first last, ‖pathSpeed trace p‖ ≤ SI.light := by
    apply along_lives (measurableSet_le trace_observable.joint.snd.norm measurable_const)
    filter_upwards [q.causal] with H j
    exact ae_of_all _ fun t => Current.speed j.2.2 t
  rw [← q.living,Measure.fst] at w
  exact ae_of_ae_map measurable_fst.aemeasurable w

theorem Complete.inner_int (q : Complete h a P) :
    Integrable (fun z => ⟪pathSpeed trace z.1,transportVelocity z.2⟫) (coupled a P) := by
  let := q.finite_coupling
  have m := meas_inner ((trace_observable (S:=S)).joint.snd.comp
    (measurable_fst (β:=Mark))) (measurable_transportVelocity.comp measurable_snd)
  refine (integrable_const (SI.light * SI.light)).mono' m.aestronglyMeasurable ?_
  filter_upwards [q.speed] with z k
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul k (speed_cap z.2) (norm_nonneg _) light_pos.le)

theorem Complete.pair (q : Complete h a P) :
    (∫ z, ⟪pathSpeed trace z.1,transportVelocity z.2⟫ ∂coupled a P) = pathAction P := by
  let := q.finite_population
  have k := q.inner_int
  unfold coupled at k ⊢
  rw [Measure.integral_compProd k]
  apply integral_congr_ae
  filter_upwards [q.mean] with p hp
  have j : Integrable transportVelocity (kernel a p) :=
    (integrable_const SI.light).mono' measurable_transportVelocity.aestronglyMeasurable
      (ae_of_all _ speed_cap)
  rw [integral_inner j,hp,real_inner_self_eq_norm_sq]
  rfl

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
