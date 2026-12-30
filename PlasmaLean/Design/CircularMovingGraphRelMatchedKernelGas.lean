/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelExterior

/-! # The precise support and regular open set of the mollified gas -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}
variable {R : ℝ} {y n : Space}

theorem into_interior (a : Rolling O R) (g : r < infDist x O) :
    x ∈ interior (thickening r O)ᶜ := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(continuous_infDist_pt O).continuousAt.eventually (lt_mem_nhds g)] with y h
  exact fun b => h.not_gt ((mem_thickening_iff_infDist_lt a.nonempty).mp b)

theorem region (a : Rolling O R) (p : 0 < r) (u : r < R) :
    Region (thickening r O) := by
  refine ⟨isOpen_thickening,?_⟩
  intro x hx
  have m : r ≤ infDist x O := le_of_not_gt fun b =>
    hx ((mem_thickening_iff_infDist_lt a.nonempty).mpr b)
  rcases m.eq_or_lt with e|e
  · obtain ⟨y,n,k,v,b⟩ := exterior a (p.trans_le m)
    rw [← e] at v
    apply Metric.mem_closure_iff.mpr
    intro ε j
    obtain ⟨t,w,f⟩ := exists_between (lt_min u (lt_add_of_pos_right r j))
    refine ⟨y+t • n,into_interior a (w.trans_le (ray_distance a k b (lt_min_iff.mp f).1.le)),?_⟩
    rw [v,axial k,abs_of_nonpos (sub_nonpos.mpr w.le)]
    linarith [(lt_min_iff.mp f).2]
  exact subset_closure (into_interior a e)

theorem outside (a : Rolling O R) (p : 0 < r) (b : x ∉ thickening r O) :
    fraction r O x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem a.openSet.measurableSet] with y hy
  exact zero p (le_of_not_gt fun t => b
    (mem_thickening_iff.mpr ⟨y,hy,by rwa [dist_eq_norm]⟩))

theorem support (a : Rolling O R) (p : 0 < r) (u : r ≤ R) :
    x ∈ thickening r O ↔ 0 < fraction r O x := by
  constructor
  · intro hx
    have j := (mem_thickening_iff_infDist_lt a.nonempty).mp hx
    let t := min (1/2) (1 - infDist x O/r)
    have m : t ∈ Ioc (0:ℝ) (1/2) :=
      ⟨lt_min (by norm_num) (sub_pos.mpr ((div_lt_one p).mpr j)),min_le_left _ _⟩
    have v : infDist x O ≤ r*(1-t) := by
      rw [mul_comm,← div_le_iff₀ p]
      linarith only [show t ≤ 1-infDist x O/r from min_le_right _ _]
    exact lt_of_lt_of_le (mul_pos (mul_pos lower_pos (pow_pos m.1 6)) (tail_pos t))
      (mass_lower p ⟨m.1,by linarith [m.2]⟩ (cap a p u m v))
  exact fun h => by_contra fun b => h.ne' (outside a p b)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
