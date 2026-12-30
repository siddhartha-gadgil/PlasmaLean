/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailBias

/-! # Absorb the mixed polynomial factor in a weaker exponential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}

private theorem absorb {Y Z : ℝ} (p : 0 < a) (y : 0 ≤ Y) (z : 0 ≤ Z) (u : 0 ≤ s) :
    (Y+s*Z)*Real.exp (-a*s) ≤ (Y+2/a*Z)*Real.exp (-(a/2)*s) := by
  rw [show -a*s = -((a/2)*s) + -(a/2)*s by ring,Real.exp_add,← mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine add_le_add (mul_le_of_le_one_right y
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) ?_
  have e := mul_le_of_le_one_right (show 0 ≤ 2/a*Z by positivity) (exp_absorb ((a/2)*s))
  exact le_trans (by field_simp; exact le_rfl) e

theorem Damped.decay [CompleteSpace H] (h : Damped fast G X a A B)
    (slow : P →L[ℝ] H) :
    ∃ K, Decaying (transient slow fast G X) (a/2) K := by
  have p := h.pos
  have b := h.price
  have c := h.kernel
  refine ⟨‖slow‖*B/a + A*‖X‖/a + 2/a*(A*B),by positivity,by positivity,?_,?_⟩
  · exact ((h.measurable slow).sub
      ((continuous_id'.smul continuous_const).add continuous_const).stronglyMeasurable).aestronglyMeasurable
  intro s u
  exact (h.transient_bound slow u).trans (absorb p (by positivity) (by positivity) u)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
