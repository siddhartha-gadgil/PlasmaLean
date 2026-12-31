/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthJump

/-! # A supporting line for the exponential profile -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

/-- The supporting line for u log² u at u = exp(−A), restricted to
the range 0 < u ≤ exp(−1) of the kernel. -/
theorem support_log {t A : ℝ} (a : 1 ≤ A) (b : 1 ≤ t) :
    t^2 * Real.exp (-t) ≤ (A^2-2*A) * Real.exp (-t) + 2*A * Real.exp (-A) := by
  let f (s : ℝ) := (A^2-2*A-s^2) * Real.exp (-s)
  have d (s : ℝ) : HasDerivAt f ((s-A)*(s+A-2) * Real.exp (-s)) s := by
    convert (((hasDerivAt_id' s).pow 2).const_sub (A^2-2*A)).mul
      (hasDerivAt_id' s).neg.exp using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have l : f A ≤ f t := by
    rcases le_total A t with h|h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici A)
        (fun s _ => (d s).continuousAt.continuousWithinAt)
        (fun s _ => (d s).differentiableAt.differentiableWithinAt) ?_ le_rfl h h
      intro s hs
      have k : A ≤ s := interior_subset hs
      rw [(d s).deriv]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr k) (by linarith)) (Real.exp_pos _).le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 1 A)
        (fun s _ => (d s).continuousAt.continuousWithinAt)
        (fun s _ => (d s).differentiableAt.differentiableWithinAt) ?_ ⟨b,h⟩ ⟨a,le_rfl⟩ h
      intro s hs
      have k : s ∈ Icc 1 A := interior_subset hs
      rw [(d s).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k.2) (by linarith [k.1]))
        (Real.exp_pos _).le
  unfold f at l
  linarith only [l]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
