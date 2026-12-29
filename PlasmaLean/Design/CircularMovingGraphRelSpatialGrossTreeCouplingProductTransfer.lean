/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductLive

/-! # Transferring the live occupation covariances to laboratory time -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

def activeRate (g : Marked → ℝ) := liveSet.indicator (g ∘ sampleMark)

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem active_integral {g : Marked → ℝ} (k : Integrable g Q) :
    Integrable (activeRate g) (P.prod labTime) ∧
      (∫ z, activeRate g z ∂P.prod labTime) = ∫ z, g z ∂Q := by
  rw [← p.live_occupation] at k ⊢
  unfold activeRate
  rw [integrable_indicator_iff measurable_liveSet,integral_indicator measurable_liveSet]
  exact ⟨(integrable_map_measure k.aestronglyMeasurable
    sampleMark_meas.aemeasurable).mp k,(integral_map sampleMark_meas.aemeasurable
      k.aestronglyMeasurable).symm⟩

theorem active_window {g : Marked → ℝ} (k : Integrable g Q) (v w : I) :
    (∫ z in (labClock P).span v w, activeRate g z ∂(labClock P).law) =
      ∫ z in p.physicalTime.span v w, g z ∂Q := by
  have e := p.physicalTime.span_meas v w
  rw [← integral_indicator e,← (p.active_integral (k.indicator e)).2,
    ← integral_indicator ((labClock P).span_meas v w)]
  apply integral_congr_ae
  have a := (Measure.quasiMeasurePreserving_fst (ν:=labTime)).ae p.lived_eq
  filter_upwards [a] with z d
  by_cases h : z ∈ liveSet
  · have l : sampleMark z ∈ p.physicalTime.span v w ↔ z ∈ (labClock P).span v w := by
      change (travel z.1 z.2).1 ∈ Ioc v.val w.val ↔ z.2 ∈ Ioc v.val w.val
      rw [d _ h]
    by_cases c : z ∈ (labClock P).span v w
    · simp [activeRate,h,c,l.mpr c]
    simp [activeRate,h,c,mt l.mp c]
  by_cases c : z ∈ (labClock P).span v w <;> simp [activeRate,h,c]

theorem active_covariation {X Y : I → Book → ℝ} {g : Marked → ℝ}
    (k : Covariation p.physicalTime available X Y g) :
    Covariation (labClock P) available X Y (activeRate g) := by
  refine ⟨k.left,k.right,(p.active_integral k.integrable).1,?_⟩
  intro v w h f d
  rw [k.increments v w h f d]
  have m := d.lifted k.integrable
  apply Eq.trans (p.active_window m v w).symm
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases a : z ∈ liveSet <;> simp [activeRate,a]
  exact Or.inl rfl

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
