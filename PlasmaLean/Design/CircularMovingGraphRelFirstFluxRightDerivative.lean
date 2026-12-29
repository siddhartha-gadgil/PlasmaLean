/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCellSum

/-! # The first cumulative flux derivative from the exact weak kinetic equation -/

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

/-- A phase-space analogue of the translation formula. The spatial trace
uses no boundary values of a rough solution, only its integrated balance.
The rate includes the actual source term of the momentum test. -/
theorem Surface.transfer_limit (b : Surface D) (e : Interface W D A U)
    (s : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) (l : JumpLaw D A U u μ) :
    Tendsto (fun t => release D u w t / t) (𝓝[>] 0)
      (𝓝 (∫ p, w p * b.loss (u.V p) ∂μ)) := by
  obtain ⟨a⟩ := probes b.regular
  let K := (∫ p, ‖w p‖ ∂μ)*b.area + 4*a.C*u.M*(∫ p, ‖w p‖ ∂cap u.R)
  have n : 0 ≤ K := add_nonneg
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) b.area_pos.le)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) a.pos.le) u.nonneg)
      (integral_nonneg fun _ => norm_nonneg _))
  apply Envelope.exact_limit n
  intro ε h
  obtain ⟨P⟩ := covering u.velocity (max u.R R) h
  exact P.envelope (le_max_left _ _) a b e h
    (s.mono fun _ hp => closedBall_subset_closedBall (le_max_right _ _) hp) c l

theorem Surface.transfer_derivative (b : Surface D) (e : Interface W D A U)
    (s : ∀ᵐ p ∂μ, p ∈ closedBall (0:Space) R)
    (c : ContDiff ℝ ∞ w) (l : JumpLaw D A U u μ) :
    HasDerivWithinAt (release D u w) (∫ p, w p * b.loss (u.V p) ∂μ) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  refine (b.transfer_limit e s c l).congr' (Eventually.of_forall fun t => ?_)
  have h : release D u w 0 = 0 := by simp [release,exported]
  rw [slope_def_field,h,sub_zero,sub_zero]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
