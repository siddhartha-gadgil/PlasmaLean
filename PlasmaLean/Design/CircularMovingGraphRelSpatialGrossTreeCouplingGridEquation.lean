/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMarked

/-! # All conditional generator identities on the common dense history -/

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
variable {S : Set Stamp} {A : Finset Stamp → FiniteMeasure Book}
    {B : Finset Stamp → FiniteMeasure Marked} {X : FiniteMeasure Book} {Y : FiniteMeasure Marked}

namespace Refining
variable (p : Refining D y i A B X Y)
include p

/-- One and the same pair of limiting measures satisfies every smooth
kinetic identity on every ordered pair of sampled times, with the
earlier history available for conditioning. -/
theorem equation (z : KineticBalance D y i R) (h : a ≤ b) (g : u ∈ tests y i)
    (w : BoundedContinuousFunction Book ℝ) :
    (∫ z, w (through a z) * u.1 (z b) ∂(X : Measure Book)) -
      (∫ z, w (through a z) * u.1 (z a) ∂(X : Measure Book)) =
      ∫ z in during (instant a) (instant b),
        w (through a z.1) * u.2.1 z.2 ∂(Y : Measure Marked) := by
  have d := (p.ledger ∅).regular
  have m := forward d z (show 0 ∈ I by norm_num [I]) (show 10 ∈ I by norm_num [I]) (by norm_num)
  obtain ⟨v,_,k⟩ := m.regular _ g
  have j (c : Stamp) : Integrable u.1 (snapshot D y i (instant c)) := by
    have := snapshot_finite d y i (instant c)
    exact compact_int (compact d y i 0 10) (snapshot_inside d y i c.property) v
  let f := w.compContinuous ⟨through a,through_cont a⟩
  let e := f.compContinuous (⟨Prod.fst,continuous_fst⟩ : C(Marked,Book))
  have l := (p.endpoint_limit b f (j b)).sub (p.endpoint_limit a f (j a))
  have r := p.marked_limit (instant a) (instant b) e k
  refine tendsto_nhds_unique (l.congr' ?_) r
  filter_upwards [included a,included b] with F s t
  exact (p.ledger F).dynkin _ s _ t h _ g w

end Refining

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
