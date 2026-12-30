/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressRow

/-! # What a nonnegative quadratic angular modulation forces on each populated sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {D : Matched.Seed} {r l N : ℝ} {a : Space} {c : Slots → ℝ} {b : Slots → Space}

theorem ray (g : Invariant D.packet.f) (hr : 0 < r) (hl : 0 < l)
    (pos : ∀ y, 0 ≤ Layer.density D.packet r l N a c b y)
    {u : Space} (p : D.packet.f u ≠ 0) {e : Space} (n : ‖e‖ = 1) :
    0 ≤ N + ‖u‖^2 * tensor c b e := by
  have test (v : Space) (h : ‖v‖ = ‖u‖) : 0 ≤ shape N a c b v := by
    have f := (D.packet.p u).lt_of_ne (Ne.symm p)
    have s := pos (l • v)
    simp only [Layer.density,inv_smul_smul₀ hl.ne',g v u h] at s
    exact nonneg_of_mul_nonneg_right s (by positivity)
  have scale (t : ℝ) : tensor c b (t • e) = t^2 * tensor c b e := by
    rw [tensor,tensor,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tracefree,tracefree,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs]
    ring
  have h := test (‖u‖ • e) (by simp [norm_smul,n])
  have k := test ((-‖u‖) • e) (by simp [norm_smul,n])
  rw [shape,scale,real_inner_smul_right] at h k
  linarith

theorem sphere (g : Invariant D.packet.f) (hr : 0 < r) (hl : 0 < l)
    (pos : ∀ y, 0 ≤ Layer.density D.packet r l N a c b y)
    {e : Space} (n : ‖e‖ = 1) :
    ∀ᵐ u ∂D.law, 0 ≤ N + ‖u‖^2 * tensor c b e := by
  let K := {u : Space | 0 ≤ N + ‖u‖^2 * tensor c b e}
  have h : IsClosed K := isClosed_le continuous_const (by fun_prop)
  exact D.lives.mono fun _ m => closure_minimal
    (show Function.support D.packet.f ⊆ K from fun _ p => ray g hr hl pos p n) h m

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
