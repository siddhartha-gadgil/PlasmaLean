/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartContinuous

/-! # Simultaneous physical motion and conversion martingales -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

/-- A past-measurable function and a globally measurable null modification
are both observable in the same filtration. -/
theorem history_congr {Z : Type} [MeasurableSpace Z] {f g : Run → Z}
    (m : Measurable f) (l : Measurable[physicalHistory r Q j] g) (e : f =ᵐ[Q] g) :
    Measurable[physicalHistory r Q j] f := by
  intro A b
  obtain ⟨_,V,p,v⟩ := l b
  refine ⟨m b,V,p,?_⟩
  filter_upwards [e,v] with x i n
  exact (show f x ∈ A ↔ g x ∈ A by rw [i]).trans n

theorem Complete.adapted_conversion (q : Complete D y i a J F U r Q) :
    StronglyAdapted (physicalHistory r Q) (compensated a) := by
  intro j
  have p := q.excursions.rate
  have l : Measurable (accumulated a j) :=
    (pathRisk_meas p 0 j.val).ennreal_toReal
  have m := history_congr l (q.debit_known j p) (q.accrual.mono fun _ v => v j)
  exact (stronglyMeasurable_const.indicator
    (history_embed r Q j _ (kinetic_ended r j))).sub m.stronglyMeasurable

theorem Complete.conversion_martingale (q : Complete D y i a J F U r Q) :
    Martingale (compensated a) (physicalHistory r Q) Q := by
  have := q.joined.finite
  have m := q.adapted_conversion
  have b := q.martingale.integrable
  refine ⟨m,?_⟩
  intro j k e
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((physicalHistory r Q).le j) (b k)
    (fun _ _ _ => (b j).integrableOn) ?_ (m j).aestronglyMeasurable
  intro T v _
  obtain ⟨_,A,t,l⟩ := v
  rw [Measure.restrict_congr_set l]
  exact q.centered e (kinetic_le r j A t)

/-- The same observations give both the conversion compensator and
the continuous martingale problem for the stopped kinetic equation. -/
theorem Complete.physical_martingales (q : Complete D y i a J F U r Q) (d : Regular D) :
    Martingale (compensated a) (physicalHistory r Q) Q ∧
    (∀ᵐ h ∂Q, ∀ j : I, compensated a j h = countBefore j h - debit a h j.val) ∧
    ∀ u ∈ tests y i, Martingale (kineticProcess u) (physicalHistory r Q) Q ∧
      (∀ᵐ h ∂Q, Continuous (correctedPhase u h)) := by
  refine ⟨q.conversion_martingale,?_,fun _ l =>
    ⟨q.generator_martingale d l,q.continuous_process d l⟩⟩
  filter_upwards [q.accrual] with h e j
  rw [compensated,Pi.sub_apply,e]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
