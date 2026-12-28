/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketTube

/-! # Flux estimate on the occupied wedge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T : ℝ} {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem tube_deriv (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ)
    (k : Cone.TangentTest χ) {t : ℝ} (b : t ∈ Icc 0 T) {x : Space} (p : |x 2| < t)
    (u : Space) :
    fderiv ℝ (tube θ ρ χ) (t,x) (1,u) = -ξ t * spatial ρ χ x +
      θ t * fderiv ℝ χ (lateral x) (lateral u) := by
  let y := (t,x)
  have e : tube θ ρ χ =ᶠ[𝓝 y] fun z => θ z.1 * χ (lateral z.2) := by
    have w : Continuous (fun z : ℝ × Space => |z.2 2|) := by fun_prop
    filter_upwards [w.continuousAt.eventually (gt_mem_nhds (p.trans_le b.2))] with z r
    rw [tube,spatial,c.2.2.2.1 _ (le_of_lt r),one_mul]
  have d := (a.deriv t b).hasFDerivAt.comp y
    (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt
  have l := ((k.1.differentiable (by simp) (lateralPart y)).hasFDerivAt).comp y
    lateralPart.hasFDerivAt
  have j := (d.mul l).fderiv
  change fderiv ℝ (fun z : ℝ × Space => θ z.1 * χ (lateral z.2)) y = _ at j
  rw [e.fderiv_eq,j]
  change θ t * fderiv ℝ χ (lateral x) (lateral u) + χ (lateral x) * (1 * -ξ t) = _
  rw [spatial,c.2.2.2.1 _ (p.le.trans b.2),one_mul]
  ring

theorem tube_stream (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ)
    (k : Cone.TangentTest χ) {t : ℝ} (b : t ∈ Icc 0 T) {x : Space} (p : |x 2| < t)
    {u : Space} (v : ‖u‖ ≤ 1) :
    fderiv ℝ (tube θ ρ χ) (t,x) (1,u) ≤ -ξ t * spatial ρ χ x +
      θ t * (2 * Cone.beta (lateral x)) := by
  rw [tube_deriv a c k b p u]
  have g := ((fderiv ℝ χ (lateral x)).le_opNorm (lateral u)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((lateral_bound u).trans v)).trans
      (k.2.2 _).2.2)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self _).trans g) (a.nonneg _))

theorem tube_terminal (a : TimeTest T θ ξ) (ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) :
    ∃ t < T, ∀ y : ℝ × Space, t ≤ y.1 → tube θ ρ χ y = 0 := by
  obtain ⟨t,l,j⟩ := a.stop
  exact ⟨t,l,fun y p => by rw [tube,j _ p,zero_mul]⟩

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
