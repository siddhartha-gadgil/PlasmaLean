/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointZeroMean

/-! # Integrable domination of all stopped increments -/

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


variable {X : ℝ → Book → ℝ} {j : Fin 3} {u : Transition.Jet State}


theorem bisect_dominated [IsFiniteMeasure μ] (m : Measurable r)
    {H : Enlarged → ℝ} (h : Integrable H (μ.map Prod.fst)) :
    Integrable H ((bisect r μ).map Prod.fst) := by
  rw [bisect_fst m,integrable_add_measure]
  refine ⟨h,?_⟩
  have l := congrArg (Measure.map Prod.fst) (retain (μ:=μ) m)
  rw [Measure.map_add _ _ measurable_fst] at l
  rw [← l,integrable_add_measure] at h
  exact h.2

theorem rounds_dominated (m : Measurable r) (p : WeakSDE D y i F U)
    {H : Book → ℝ} (h : Integrable H F) (n : ℕ) :
    Integrable (H ∘ Prod.fst) ((rounds r (whole F) n).map Prod.fst) := by
  have := p.finite
  have f (n : ℕ) : IsFiniteMeasure (rounds r (whole F) n) := by
    induction n with
    | zero => rw [rounds,whole]; infer_instance
    | succ n k => rw [rounds]; infer_instance
  induction n with
  | zero =>
    rw [rounds,whole,Measure.map_map measurable_fst initial_meas,
      show Prod.fst ∘ initial = id from rfl,Measure.map_id]
    rw [← p.projection] at h
    exact h.comp_measurable measurable_fst
  | succ n k =>
    have := f n
    exact bisect_dominated m k

/-- A single integrable envelope for all physical evaluation times. -/
def Envelope (F : Measure Book) (X : ℝ → Book → ℝ) :=
  ∃ H : Book → ℝ, Integrable H F ∧ ∀ᵐ z ∂F, ∀ t ∈ I, ‖X t z‖ ≤ H z

theorem Envelope.control (e : Envelope F X) (k : Measurable (Function.uncurry X))
    (d : Regular D) (p : WeakSDE D y i F U) (m : Measurable r) (b : ∀ x, r x ≤ 3)
    (n : ℕ) : Fluctuation (rounds r (whole F) n) X := by
  obtain ⟨H,l,h⟩ := e
  have a := partition_n d p m b n
  have q := (rounds_dominated m p l n).comp_measurable measurable_fst
  rw [← p.projection] at h
  intro s v
  apply (q.add q).mono' (change_meas k s v).aestronglyMeasurable
  filter_upwards [a.tracks d p,a.inherit (ae_of_ae_map measurable_fst.aemeasurable h)] with z g u
  have j (s : I) : min s.val z.2.2 ∈ I :=
    ⟨le_min s.property.1 g.life.2.2.1,(min_le_left ..).trans s.property.2⟩
  exact (norm_sub_le _ _).trans (add_le_add (u _ (j v)) (u _ (j s)))

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
