/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSelect

/-! # A jointly measurable momentum kernel on the full trajectory -/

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

theorem conditional_meas {ρ : ℝ → Space → ℝ} {J : ℝ → Space → Space} {L : Cloud}
    (m : Law ρ J L) : Measurable (conditional L) := by
  apply Measure.measurable_of_measurable_coe
  intro A h
  exact m.conditional_joint (h.preimage measurable_snd)

theorem choose_meas {A B C R : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace R] [Countable A] [MeasurableSingletonClass A]
    {f : A → B → C} {u : R → A} {v : R → B}
    (k : ∀ a, Measurable (f a)) (j : Measurable u) (l : Measurable v) :
    Measurable (fun p => f (u p) (v p)) := by
  have b : Measurable (Function.uncurry f) := measurable_from_prod_countable_right k
  exact b.comp (j.prodMk l)

theorem label_cloud (a : ∀ v : S, Segments D y i (g v) v δ) :
    Measurable (fun p : ℝ × Route S =>
      conditional (cloud y i (g (label p))) (observedAt trace p)) := by
  have z : Measurable (observedAt (trace (S:=S))) := measurable_fst.prodMk trace_meas
  exact choose_meas (f:=fun v : S => conditional (cloud y i (g v)))
    (fun v => conditional_meas (a v).lift.law) label_meas z

/-- A conditional observation at a specified point of a complete path.
Only the live restriction of the base measure is used below. -/
def kernel (a : ∀ v : S, Segments D y i (g v) v δ) :
    ProbabilityTheory.Kernel (ℝ × Route S) Mark :=
  ⟨_,label_cloud a⟩

instance finite_kernel : ProbabilityTheory.IsFiniteKernel (kernel a) := by
  refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
  intro p
  change conditional (cloud y i (g (label p))) (observedAt trace p) univ ≤ _
  rw [conditional,smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

theorem Valid.kernel_eq (q : Valid D y i δ g H)
    (a : ∀ v : S, Segments D y i (g v) v δ) (b : NoJoin H t) (k : Active H t n) :
    kernel a (t,H) = conditional (cloud y i (g (entry H n).1)) (t,trace H t) := by
  change conditional (cloud y i (g (entry H (index (t,H))).1)) (t,trace H t) = _
  rw [q.index_eq b k]

theorem Valid.kernel_read (q : Valid D y i δ g H)
    (a : ∀ v : S, Segments D y i (g v) v δ) :
    ∀ᵐ t ∂volume.restrict (Icc (first H) (last H)),
      IsProbabilityMeasure (kernel a (t,H)) ∧
      (∫ m, transportVelocity m ∂kernel a (t,H)) = deriv (trace H) t ∧
      ∀ᵐ m ∂kernel a (t,H), ‖transportVelocity m - deriv (trace H) t‖ ≤ 2*δ := by
  filter_upwards [q.readings,ae_restrict_of_ae (interior H)] with t r b
  obtain ⟨n,u,_⟩ := r
  rw [q.kernel_eq a b.noJoin u.current]
  exact ⟨u.marks.probability,u.marks.expected,u.accuracy⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
