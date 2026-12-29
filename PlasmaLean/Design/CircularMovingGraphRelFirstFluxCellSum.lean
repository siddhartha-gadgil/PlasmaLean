/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCellLimit

/-! # A partition-independent bound for the time-averaged transfer -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open Cuts.PhaseMoment

variable {ε : ℝ} {w : Space → ℝ} {u : Capped W}
variable {μ : Measure Space} [IsFiniteMeasure μ] {R : ℝ} {V : Space → Space}
variable {A U : Set Space}

/-- Every initial smooth momentum moment has the same spatial jump law,
as tested by that moment. -/
def JumpLaw (D A U : Set Space) (u : Capped W) (μ : Measure Space) :=
  ∀ w : Space → ℝ, ContDiff ℝ ∞ w → ∃ b : ℝ, Jump D A U (u.moment w) b (∫ p, w p ∂μ)

theorem Covering.envelope (P : Covering u.V R ε) (L : u.R ≤ R)
    (a : Probes D) (b : Surface D) (e : Interface W D A U)
    (h : 0 < ε) (s : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) (l : JumpLaw D A U u μ) :
    Envelope (fun t => release D u w t / t) (∫ p, w p * b.loss (u.V p) ∂μ)
      (ε*((∫ p, ‖w p‖ ∂μ)*b.area + 4*a.C*u.M*(∫ p, ‖w p‖ ∂cap u.R))) := by
  let Y := P.restrict L
  choose d q using fun v => l _ (Y.test c v)
  have i := Envelope.sum Y.j (fun v => Y.slab a b e h c v (q v))
  apply i.shift
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 10)] with t ht
    rw [Y.release_sum a e.sub c (Ioc_subset_Icc_self ht),Finset.sum_div]
  rw [← Finset.mul_sum,← Finset.mul_sum,Y.account c]
  have k : |(∑ v ∈ Y.j, (∫ p, Y.weight w v p ∂μ) * b.loss v) -
      (∫ p, w p * b.loss (u.V p) ∂μ)| ≤ (∫ p, ‖w p‖ ∂μ) * (b.area*ε) :=
    P.loss_total b s c u.velocity.continuous
  exact le_trans (add_le_add k le_rfl) (le_of_eq (by ring))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
