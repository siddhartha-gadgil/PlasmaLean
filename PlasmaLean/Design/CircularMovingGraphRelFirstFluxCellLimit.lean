/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCellExcess

/-! # Uniform geometric error of the finite velocity approximation -/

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

namespace Covering

variable (P : Covering V R ε)

theorem loss_error (b : Surface D) (h : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) (k : Continuous V) (v : Space) :
    |(∫ p, P.weight w v p ∂μ) * b.loss v -
      (∫ p, P.weight w v p * b.loss (V p) ∂μ)| ≤
      (∫ p, ‖P.weight w v p‖ ∂μ) * (b.area*ε) := by
  have a := supported_int h (P.test c v).continuous
  have i : Integrable (fun p => P.weight w v p * b.loss (V p)) μ := supported_int h ((P.test c v).continuous.mul (b.loss_cont.comp k))
  rw [← integral_mul_const,← integral_sub (a.mul_const (b.loss v)) i,
    ← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (a.norm.mul_const _)
  filter_upwards with p
  rw [← mul_sub,norm_mul]
  by_cases n : P.ψ v p = 0
  · simp [weight,n]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_sub_rev]
  exact (b.loss_change _ _).trans (mul_le_mul_of_nonneg_left (P.close v p n) b.area_pos.le)

theorem loss_total (b : Surface D) (h : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) (k : Continuous V) :
    |(∑ v ∈ P.j, (∫ p, P.weight w v p ∂μ) * b.loss v) -
      (∫ p, w p * b.loss (V p) ∂μ)| ≤ (∫ p, ‖w p‖ ∂μ) * (b.area*ε) := by
  rw [← P.loss_sum b h c k,← P.cost h c,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs _ P.j)
    (Finset.sum_le_sum (fun v _ => P.loss_error b h c k v))

end Covering

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
