/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinDrift

/-! # Individual velocity and momentum laws survive the gluing -/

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

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

/-- Physical conditions carried by every visited piece, including
the exact drift and conditional phase observations on its live part. -/
structure Accurate (D : Set Space) (y : SI.System W) (i : Fin 4) (δ : ℝ)
    (g : Space → Space → ℝ) (u : Piece S) : Prop where
  motion : Trajectory D (beginAt u) (endAt u) (path u)
  exact : Action.Tracks ((y.u i).moment (g u.1)) (Windows.flow y i (g u.1))
    (beginAt u) (endAt u) (path u)
  marks : ∀ᵐ t ∂volume.restrict (Icc (beginAt u) (endAt u)),
    ObservationAt (cloud y i (g u.1)) (t,path u t) (deriv (path u) t)
  close : Follows (cloud y i (g u.1)) u.1 δ (beginAt u) (endAt u) (path u)

theorem pool_accurate (r : Windows.Resolved D y i δ S h g a) :
    ∀ᵐ u ∂poolLaw a, Accurate D y i δ g u := by
  filter_upwards [pool_motion,pool_strict,pool_prescribed r] with z m b p
  have q := tracks_of_velocity m b p
  have s := r.partition.smooth z.1 z.1.property
  have n := r.partition.nonneg z.1 z.1.property
  have k : ∀ᵐ t ∂volume.restrict (Icc (beginAt z) (endAt z)),
      ObservationAt (cloud y i (g z.1)) (t,path z t) (deriv (path z) t) := by
    filter_upwards [p] with t ht
    rw [ht.2]
    exact (weighted_law y i s n).reading ht.1
  exact ⟨m,q,k,(r.partition.around z.1 z.1.property).follows y s m k⟩

structure Valid (D : Set Space) (y : SI.System W) (i : Fin 4) (δ : ℝ)
    (g : Space → Space → ℝ) (H : Route S) : Prop where
  positive : 0 < Join.length H
  linked : Linked left right H
  pieces : ∀ n < Join.length H, Accurate D y i δ g (entry H n)

theorem valid (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) :
    ∀ᵐ H ∂P, Valid D y i δ g H := by
  filter_upwards [Joined.positive j,Joined.linked j,Joined.occurs j (pool_accurate r)] with H p q k
  exact ⟨p,q,k⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
