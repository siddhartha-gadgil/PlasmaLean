/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointInitial

/-! # Gaussian increments in the observable past of restarted segments -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {s v : I} {A : Set Piece} {p : Proposal} {B : Set Enlarged} {q : ℝ≥0∞}


open Stochastic

theorem predict_whole (d : Regular D) (h : WeakSDE D y i F U) (k : MeasurableSet B)
    (c : ∀ T, MeasurableSet[enlargedPast s] T →
      enlargedLaw F (T ∩ B) = enlargedLaw F T * q) : Predict (whole F) s B q := by
  intro A a
  obtain ⟨T,j,e⟩ := a.initial_past d h
  rw [whole,Measure.map_apply initial_meas (a.meas.inter (measurable_fst k)),
    Measure.map_apply initial_meas a.meas,preimage_inter,
    show initial ⁻¹' (Prod.fst ⁻¹' B) = B from rfl,
    measure_congr (show (initial ⁻¹' A ∩ B) =ᵐ[enlargedLaw F] (T ∩ B) from
      e.mono fun _ l => and_congr_left' l),measure_congr e,c T j]

/-- Future increments of the parent Brownian driver remain Gaussian
after conditioning on the observed segment start, the censored end
label, and the full driver and phase history through the same time.
The observation is made on pieces already launched. -/
def Fresh (μ : Measure Piece) (U : Fin 3 → I → Enlarged → ℝ) :=
  ∀ s v : I, ∀ j : s ≤ v, ∀ A, Seen s A →
    (μ.restrict A).map (Levy.increment U s v ∘ Prod.fst) = μ A • Levy.normal j

theorem fresh (d : Regular D) (h : WeakSDE D y i F U)
    (m : Measurable r) (n : ℕ) : Fresh (rounds r (whole F) n) U := by
  intro s v j A a
  have l : Levy.Standard (enlargedLaw F) enlargedPast U := h.driver
  have k := l.measurable_increment s v
  have := h.finite
  have : IsFiniteMeasure (whole F) := by unfold whole; infer_instance
  ext S b
  have p : Predict (whole F) s ((Levy.increment U s v) ⁻¹' S) (Levy.normal j S) := by
    apply predict_whole d h (k b)
    intro T e
    have z := congrArg (fun ν : Measure Space => ν S) (h.gaussian s v j T e)
    change ((enlargedLaw F).restrict T).map (Levy.increment U s v) S = _ at z
    rw [Measure.map_apply k b,Measure.restrict_apply (k b),inter_comm] at z
    exact z
  rw [Measure.map_apply (k.comp measurable_fst) b,
    Measure.restrict_apply ((k.comp measurable_fst) b),inter_comm]
  exact p.iterate m (k b) (measure_ne_top _ _) n A a

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
