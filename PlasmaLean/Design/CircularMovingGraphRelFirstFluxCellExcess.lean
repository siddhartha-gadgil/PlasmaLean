/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCellControl

/-! # Integrating smooth velocity cells against any bounded launch excess -/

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

theorem supported_int (h : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : Continuous w) : Integrable w μ := by
  obtain ⟨C,i⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn c.continuousOn
  exact (integrable_const C).mono' c.aestronglyMeasurable (h.mono i)

namespace Covering

variable (P : Covering V R ε)

def restrict {r : ℝ} (h : r ≤ R) : Covering V r ε where
  j := P.j
  ψ := P.ψ
  smooth := P.smooth
  pos := P.pos
  close := P.close
  sum := fun p hp => P.sum p (closedBall_subset_closedBall h hp)

theorem cost (h : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) :
    (∑ v ∈ P.j, ∫ p, ‖P.weight w v p‖ ∂μ) = ∫ p, ‖w p‖ ∂μ := by
  rw [← integral_finsetSum P.j (f:=fun v p => ‖P.weight w v p‖)
    (fun v _ => (supported_int h (P.test c v).continuous).norm)]
  exact integral_congr_ae (h.mono fun _ hp => P.absolute w hp)

theorem loss_sum (b : Surface D) (h : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) (k : Continuous V) :
    (∑ v ∈ P.j, ∫ p, P.weight w v p * b.loss (V p) ∂μ) = ∫ p, w p * b.loss (V p) ∂μ := by
  rw [← integral_finsetSum P.j (f:=fun v p => P.weight w v p * b.loss (V p))
    (fun v _ => supported_int h ((P.test c v).continuous.mul (b.loss_cont.comp k)))]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [← Finset.sum_mul,P.total w hp]

end Covering

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
