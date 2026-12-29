/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointExcess

/-! # The path and drift equations on every live piece -/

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


variable {C : Measure State}

/-- A live segment of the original Brownian history. The full phase
trajectory is retained, and its equation is evaluated on this particular
subinterval with its actual start and stop. -/
structure FlightSegment (y : SI.System W) (i : Fin 4) (z : Piece) : Prop where
  start : (launch z).1 = z.2.1
  stop : (finish z).1 = z.2.2
  life : z.2.1 ∈ I ∧ z.2.1 < z.2.2 ∧ z.2.2 ∈ I
  continuous : ContinuousOn (travel z.1.1) (Icc z.2.1 z.2.2)
  motion : Motion y i z.1.1
  integrable : IntegrableOn (pathDrift y i z.1.1) (Ioc z.2.1 z.2.2)
  equation : ∀ v w : I, z.2.1 ≤ v.val → v ≤ w → w.val ≤ z.2.2 →
    particleMomentum z.1.1 w.val - particleMomentum z.1.1 v.val =
      (∫ t in Ioc v.val w.val, pathDrift y i z.1.1 t) +
        (pathNoise y i w z.1.1 - pathNoise y i v z.1.1)

theorem Partition.inherit {P : Enlarged → Prop} (h : Partition D y i F C μ)
    (e : ∀ᵐ z ∂enlargedLaw F, P z) : ∀ᵐ z ∂μ, P z.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (h.supported.ae_le e)

theorem Partition.tracks (h : Partition D y i F C μ) (d : Regular D) (p : WeakSDE D y i F U) :
    ∀ᵐ z ∂μ, FlightSegment y i z := by
  have e := (duration d p.toProcess).and p.toProcess.histories
  rw [← p.projection] at e
  filter_upwards [h.lengths,h.inherit p.equation_on_product,
    h.inherit (ae_of_ae_map measurable_fst.aemeasurable e)] with z l k q
  unfold valid entryState exitState at l
  have a := q.1.1.trans l.1
  have b := l.2.2.trans q.1.2.2
  have t := l.2.1
  have j := q.2.2.2.2.2.2.2.2
  have lo : z.2.1 ∈ I := ⟨a,t.le.trans b⟩
  have hi : z.2.2 ∈ I := ⟨a.trans t.le,b⟩
  refine ⟨?_,?_,⟨lo,t,hi⟩,q.2.1.mono (Icc_subset_Icc a b),k.1,
    k.2.1.mono_set (Ioc_subset_Ioc l.1 l.2.2),?_⟩
  · exact (j _ lo).trans (by rw [min_eq_left (t.le.trans l.2.2),max_eq_right l.1])
  · exact (j _ hi).trans (by rw [min_eq_left l.2.2,max_eq_right (l.1.trans t.le)])
  intro v w u o f
  have g : Ioc v.val w.val ⊆ lived z.1.1 := Ioc_subset_Ioc (l.1.trans u) (f.trans l.2.2)
  simpa only [inter_eq_self_of_subset_left g] using k.2.2 v w o

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
