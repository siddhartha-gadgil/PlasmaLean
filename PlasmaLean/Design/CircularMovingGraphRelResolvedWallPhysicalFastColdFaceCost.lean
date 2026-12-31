/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdComparison

/-! # Fixed-scale bounds independent of the size of the magnetic jump -/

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

open Forms
variable {t ξ G : ℝ} {g : ℝ → ℝ}

/-- Conditions on the geometry and the extension at a specified radius r.
No absolute bound on the jump is imposed. -/
structure PatchControl (J : Gaps u) (r t ξ : ℝ) : Prop where
  sep : Separate v r
  inner : Coherent (inside v) u.f r t
  outer : Coherent (outsideRegion v) u.g r t
  first : Oscillation (inside v) J.F r ξ
  last : Oscillation (outsideRegion v) J.G r ξ

def JumpCost (J : Gaps u) (g : ℝ → ℝ) (r G : ℝ) : Prop :=
  ∀ z : Space, ∀ y ∈ faces v, y ∈ ball z r →
    g (fraction r (outsideRegion v) z) * (r * mass r (sheets v) z) * ‖u.weight y‖ ≤
      G * J.pressure r z

theorem mass_nonnegative (v : Device τ β) (p : 0 < r) (z : Space) :
    0 ≤ mass r (sheets v) z := integral_nonneg fun _ => Mollifier.nonneg p _

/-- Separate inner and outer gradient estimates allow improvements from
more detailed geometry on either side. -/
theorem PatchControl.cost (d : PatchControl J r t ξ) (h : Scale g C) (p : 0 < r)
    (a : ξ ∈ Icc (0:ℝ) 57.6) (b : 0 < t) (e : 0 ≤ G) (c : K^2 ≤ (t*G)^2*(57.6-ξ))
    (f : TransitionPrice (inside v) g r K (fun _ => 1))
    (l : TransitionPrice (outsideRegion v) g r K (fraction r (outsideRegion v))) :
    JumpCost J g r G := by
  intro z y hy i
  have m := Mollifier.range p (inside v) z
  have n := Mollifier.range p (outsideRegion v) z
  have j := pressure_side J p z
  have u₀ := pressure_nonneg J p z
  have v₀ := mass_nonnegative v p z
  rcases hy with j₁|j₂
  · have q := fraction_inside p (d.sep.inner z y i j₁)
    rw [q]
    rw [q] at j
    have w := (h.bounds (θ:=1) ⟨zero_le_one,le_rfl⟩).1
    have x := (inner_jump J j₁).trans (d.first.scalar_le J.first p j₁ i)
    have r₁ := mul_nonneg m.1 (sub_nonneg.mpr m.2)
    have r₂ := (mul_le_of_le_one_right m.1 (sub_le_self _ m.1)).trans m.2
    apply quadratic_cost r₁ r₂ a x j.1 u₀ e b c
    refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans (f z)
    rw [mul_left_comm t,mul_left_comm t,d.sep.only_inner u p i j₁]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (d.inner.bound u.first p j₁ i) p.le) w.le
  have w := (h.bounds n).1
  have x := (outer_jump J j₂).trans (d.last.scalar_le J.last p j₂ i)
  have r₁ := mul_nonneg n.1 (sub_nonneg.mpr n.2)
  have r₂ := mul_le_of_le_one_right n.1 (sub_le_self _ n.1)
  apply quadratic_cost r₁ r₂ a x j.2 u₀ e b c
  refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans (l z)
  rw [mul_left_comm t,mul_left_comm t,d.sep.only_outer u p i j₂]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (d.outer.bound u.last p j₂ i) p.le) w.le

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
