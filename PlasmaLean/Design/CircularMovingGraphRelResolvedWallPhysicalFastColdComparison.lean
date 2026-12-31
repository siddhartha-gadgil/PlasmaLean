/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdQuadratic

/-! # The actual jumps and the full pressure on either sheet -/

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
variable {z₀ : Space}

theorem inner_jump (J : Gaps u) (p : z₀ ∈ frontier (inside v)) :
    ‖u.weight z₀‖^2 ≤ J.F z₀ := by
  rw [J.core,Traces.weight,twoJumps,piecewise_eq_of_mem _ _ _ p,Mollifier.jump]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (norm_cross_le _ _).trans (by rw [sheet_unit u.first p,one_mul])

theorem outer_jump (J : Gaps u) (p : z₀ ∈ frontier (outsideRegion v)) :
    ‖u.weight z₀‖^2 ≤ J.G z₀ := by
  have h : z₀ ∉ frontier (inside v) := fun e => p.2 (v.v.dom.oo.interior_eq.symm ▸
    v.v.nested (frontier_subset_closure e))
  rw [J.shell _ (mem_thickening_iff.mpr ⟨z₀,frontier_subset_closure p,by simp⟩),
    Traces.weight,twoJumps,piecewise_eq_of_notMem _ _ _ h,Mollifier.jump]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (norm_cross_le _ _).trans (by rw [sheet_unit u.last p,one_mul])

theorem pressure_side (J : Gaps u) (p : 0 < r) (z : Space) :
    28.8 * fraction r (outsideRegion v) z + transition r (inside v) J.F z/2 ≤ J.pressure r z ∧
    28.8 * fraction r (outsideRegion v) z + transition r (outsideRegion v) J.G z/2 ≤
      J.pressure r z := by
  obtain ⟨A,_,a⟩ := J.first.uniform
  obtain ⟨B,_,b⟩ := J.last.uniform
  have i := (transition_bound (a A le_rfl) p (Set.Subset.refl (inside v)) z).1
  have o := (transition_bound (b B le_rfl) p (Set.Subset.refl (outsideRegion v)) z).1
  have x := (Mollifier.range p (inside v) z).1
  unfold Gaps.pressure trial
  constructor <;> linarith only [i,o,x]

/-- A direct finite condition on the relative smoothing radius. It
allows the ball around the inner sheet to see only the inside of the
outer plasma. -/
def Separate (v : Device τ β) (r : ℝ) :=
  cthickening (2*r) (closure (inside v)) ⊆ outsideRegion v

theorem Separate.inner (d : Separate v r) (z w : Space) (i : w ∈ ball z r)
    (e : w ∈ frontier (inside v)) : ball z r ⊆ outsideRegion v := by
  intro y a
  have j : dist y w < 2*r := (dist_triangle y z w).trans_lt (by
    rw [dist_comm z w]; linarith only [mem_ball.mp a,mem_ball.mp i])
  exact d (thickening_subset_cthickening _ _ (ball_subset_thickening
    (frontier_subset_closure e) _ (mem_ball.mpr j)))

theorem Separate.only_inner (d : Separate v r) (u : Traces v) (p : 0 < r)
    {z w : Space} (i : w ∈ ball z r) (e : w ∈ frontier (inside v)) :
    mass r (sheets v) z = mass r (areaMeasure (innerFace v)) z := by
  have h := no_sheet u.last p (z:=z) (fun y hy k =>
    hy.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oo.mem_nhds (d.inner z w i e k))))
  refine (integral_add_measure
    (integrable_shift (μ:=areaMeasure (innerFace v)) (Mollifier.smooth r).continuous
      (Mollifier.compact p) z)
    (integrable_shift (μ:=areaMeasure (outerFace v)) (Mollifier.smooth r).continuous
      (Mollifier.compact p) z)).trans ?_
  exact (congrArg (HAdd.hAdd (mass r (areaMeasure (innerFace v)) z)) h).trans (add_zero _)

theorem Separate.only_outer (d : Separate v r) (u : Traces v) (p : 0 < r)
    {z w : Space} (i : w ∈ ball z r) (e : w ∈ frontier (outsideRegion v)) :
    mass r (sheets v) z = mass r (areaMeasure (outerFace v)) z := by
  have h := no_sheet u.first p (z:=z) (fun y hy k =>
    e.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oo.mem_nhds (d.inner z y k hy i))))
  refine (integral_add_measure
    (integrable_shift (μ:=areaMeasure (innerFace v)) (Mollifier.smooth r).continuous
      (Mollifier.compact p) z)
    (integrable_shift (μ:=areaMeasure (outerFace v)) (Mollifier.smooth r).continuous
      (Mollifier.compact p) z)).trans ?_
  exact (congrArg (fun x => x + mass r (areaMeasure (outerFace v)) z) h).trans (zero_add _)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
