/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelGas

/-! # Complete edge regularity of the normalized volume convolution -/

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

def depth (r : ℝ) (O : Set Space) (x : Space) := 1 - infDist x O / r

theorem depth_id (p : 0 < r) (O : Set Space) (x : Space) :
    r*(1-depth r O x) = infDist x O := by
  rw [depth,sub_sub_cancel,mul_div_cancel₀ _ p.ne']

theorem depth_lower (p : 0 < r) {z : Space} (e : z ∈ O) : r*(1-depth r O x) ≤ ‖x-z‖ :=
  (depth_id p O x).le.trans ((infDist_le_dist_of_mem e).trans_eq (dist_eq_norm x z))

theorem tail_mass (a : Rolling O R) (p : 0 < r) (u : r ≤ R)
    (m : depth r O x ∈ Ioc (0:ℝ) (1/2)) :
    lower * (depth r O x)^6 * tail (depth r O x) ≤ fraction r O x ∧
    fraction r O x ≤ upper * tail (depth r O x) := by
  have h : depth r O x ∈ Ioc (0:ℝ) 1 := ⟨m.1,by linarith [m.2]⟩
  exact ⟨mass_lower p h (cap a p u m (depth_id p O x).ge),
    mass_upper p h a.openSet.measurableSet (fun _ hz => depth_lower p hz)⟩

theorem near_edge (a : Rolling O R) (p : 0 < r) (u : r ≤ R)
    (e : x ∉ thickening r O) :
    ∀ᶠ y in 𝓝[thickening r O] x, depth r O y ∈ Ioc (0:ℝ) (1/2) ∧
      infDist y (thickening r O)ᶜ ≤ r*depth r O y := by
  have v : r ≤ infDist x O := le_of_not_gt (fun b =>
    e ((mem_thickening_iff_infDist_lt a.nonempty).mpr b))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((continuous_infDist_pt O).continuousAt.eventually
      (lt_mem_nhds ((half_lt_self p).trans_le v)))] with y hy b
  have z := (mem_thickening_iff_infDist_lt a.nonempty).mp hy
  change r/2 < infDist y O at b
  refine ⟨⟨sub_pos.mpr ((div_lt_one p).mpr z),?_⟩,?_⟩
  · unfold depth
    have l : (1/2:ℝ) ≤ infDist y O/r := (le_div_iff₀ p).mpr (by linarith)
    linarith
  apply (depth_distance a u ((half_pos p).trans b) z.le).trans_eq
  linarith only [depth_id p O y]

theorem regular (a : Rolling O R) (p : 0 < r) (u : r ≤ R) :
    TailRegular (thickening r O) (fraction r O) (depth r O) := by
  constructor
  · intro z hz
    refine ⟨lower,r,lower_pos,p,?_⟩
    filter_upwards [near_edge a p u hz] with y hy
    exact ⟨⟨hy.1.1,by linarith [hy.1.2]⟩,hy.2,(tail_mass a p u hy.1).1⟩
  intro w z hz
  let _ : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr a.bounded.measure_lt_top.ne
  obtain ⟨n,C,c,b⟩ := derivatives (μ:=volume.restrict O) p w
  refine ⟨n,C,c,?_⟩
  filter_upwards [near_edge a p u hz] with y hy
  exact b y _ ⟨hy.1.1,by linarith [hy.1.2]⟩ ((ae_restrict_mem
    a.openSet.measurableSet).mono fun _ m => depth_lower p m)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
