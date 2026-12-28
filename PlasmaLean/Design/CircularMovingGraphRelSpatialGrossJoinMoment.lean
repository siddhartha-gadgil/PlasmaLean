/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinPhase

/-! # The exact second moment of the observed microscopic marks -/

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

theorem fibre_square {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {L : Cloud}
    (m : Law ρ J L) (z : Event) :
    (∫⁻ p, ENNReal.ofReal (‖transportVelocity p.2‖^2) ∂fibre L z) =
      ENNReal.ofReal (Windows.second L z) := by
  have b : Measurable (fun p : Event × Mark => ENNReal.ofReal (‖transportVelocity p.2‖^2)) :=
    ((measurable_transportVelocity.comp measurable_snd).norm.pow_const 2).ennreal_ofReal
  rw [fibre,lintegral_map b measurable_prodMk_left]
  exact (ofReal_integral_eq_lintegral_ofReal (second_int m z)
    (ae_of_all _ (fun _ => sq_nonneg _))).symm

theorem Complete.mark_square (q : Complete h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    (∫ z, ‖transportVelocity z.2‖^2 ∂coupled a P) = Windows.microscopic D y i h := by
  have m : Measurable (fun p : Event × Mark => ‖transportVelocity p.2‖^2) :=
    (measurable_transportVelocity.comp measurable_snd).norm.pow_const 2
  have w := q.marked_law
  have e : (∫ p, ‖transportVelocity p.2‖^2 ∂phaseLaw D (cloud y i h)) =
      Windows.microscopic D y i h := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _))
      m.aestronglyMeasurable,phaseLaw,
      Measure.lintegral_bind (fibre_meas w).aemeasurable m.ennreal_ofReal.aemeasurable]
    simp_rw [fibre_square w]
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun _ => integral_nonneg (fun _ => sq_nonneg _)))
      (l.integrable_second b n).aestronglyMeasurable).symm
  rw [← q.phase,integral_map phasePoint_meas.aemeasurable m.aestronglyMeasurable] at e
  exact e

theorem Complete.trace_square (q : Complete h a P) :
    (∫ z, ‖pathSpeed trace z.1‖^2 ∂coupled a P) = pathAction P := by
  have b : Measurable (fun p : ℝ × Route S => ‖pathSpeed trace p‖^2) :=
    trace_observable.joint.snd.norm.pow_const 2
  have k := integral_map (μ:=coupled a P) measurable_fst.aemeasurable b.aestronglyMeasurable
  rw [← Measure.fst,q.living] at k
  exact k.symm

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
