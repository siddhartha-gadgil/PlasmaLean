/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionFunctional

/-! # The differential inequality with the sharp kinetic term -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable (e : Data D W A M ρ S J)
variable {f : ℝ × Space → ℝ} {F : Fee}

/-- The pointwise differential inequality after smoothing. There is
no support or sign condition on the potential. -/
def Directional (F : Fee) (f : ℝ × Space → ℝ) :=
  ∀ t ∈ I, ∀ x : Space, ∀ r : ℝ, ∀ v : Space, ‖v‖ ≤ SI.light*r →
    0 ≤ fderiv ℝ f (t,x) (r,v) + (⟪F.field.v x,v⟫ + F.rate*residual (r,v))

theorem Data.lower (c : ContDiff ℝ ∞ f) (q : Directional F f)
    (ht : t ∈ I) (hs : s ∈ I) (e : Data D W A M ρ S J) :
    -Clock.value D (fixed (Cone.slice (Cone.clock f) t)) ρ s ≤ Current.slope D (Cone.slice f t) J s + feeRate D ρ J F s := by
  have z := e.law.density s hs
  have d := e.region.reg
  have u := e.region.sub
  rw [Current.slope,e.fee_eval F hs,Clock.value,← integral_neg,← integral_add
    (e.law.toBalance.integrable_test d u hs (Cone.smooth c t)) (e.fee_space F hs)]
  refine integral_mono_ae (Cone.integrable_mul d (Cone.smooth (Cone.smooth_clock c) t).continuous z.1
    (ae_restrict_of_ae_restrict_of_subset u z.2)).neg
    ((e.law.toBalance.integrable_test d u hs (Cone.smooth c t)).add (e.fee_space F hs)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset u (e.law.speed s hs)] with x m
  have l := q t ht x _ _ m
  rw [Cone.pair c] at l
  change -(Cone.slice (Cone.clock f) t x * ρ s x) ≤ _
  unfold debt
  linarith only [l]

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
