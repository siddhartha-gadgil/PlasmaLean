/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxAdditive

/-! # Nonnegative weights preserve total variation of a signed momentum test -/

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

theorem cap_int {R : ℝ} (c : Continuous w) : Integrable w (cap R) :=
  (c.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall (0:Space) R)).mono_set
    ball_subset_closedBall

namespace Covering

variable {V : Space → Space} {R : ℝ} (P : Covering V R ε)

def weight (w : Space → ℝ) (v p : Space) := P.ψ v p * w p

theorem test (c : ContDiff ℝ ∞ w) (v : Space) : ContDiff ℝ ∞ (P.weight w v) :=
  (P.smooth v).mul c

theorem total (w : Space → ℝ) {p : Space} (h : p ∈ closedBall (0:Space) R) :
    ∑ v ∈ P.j, P.weight w v p = w p := by
  simp only [weight,← Finset.sum_mul,P.sum p h,one_mul]

theorem absolute (w : Space → ℝ) {p : Space} (h : p ∈ closedBall (0:Space) R) :
    ∑ v ∈ P.j, ‖P.weight w v p‖ = ‖w p‖ := by
  simp only [weight,norm_mul,Real.norm_of_nonneg (P.pos _ _),← Finset.sum_mul,P.sum p h,one_mul]

theorem account (c : ContDiff ℝ ∞ w) :
    (∑ v ∈ P.j, ∫ p, ‖P.weight w v p‖ ∂cap R) = ∫ p, ‖w p‖ ∂cap R := by
  rw [← integral_finsetSum P.j (f:=fun v p => ‖P.weight w v p‖)
    (fun v _ => (cap_int (P.test c v).continuous).norm)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
  exact P.absolute w (ball_subset_closedBall hp)

end Covering

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
