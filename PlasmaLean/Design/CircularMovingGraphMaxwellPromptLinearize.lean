/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptRegion
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineWall
public import PlasmaLean.Design.CircularMovingGraphRelCapTrace

/-! # The two open sides of a moved torus are recovered by transverse limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open scoped Asymptotics

def cone (v : Space) : Filter (ℝ × Space) := 𝓝[>] 0 ×ˢ 𝓝 v

theorem linearization {g : Space → ℝ} {x : Space} {f : Space →L[ℝ] ℝ}
    (d : HasFDerivAt g f x) (e : g x = 0) (v : Space) :
    Tendsto (fun z : ℝ × Space => g (x + z.1 • z.2) / z.1) (cone v) (𝓝 (f v)) := by
  have j := d.isLittleO.comp_tendsto (approach x v)
  have o : (fun z : ℝ × Space => x + z.1 • z.2 - x) =O[cone v]
      (fun z => z.1) := by
    apply Asymptotics.IsBigO.of_bound (‖v‖+1)
    have p : Tendsto (fun z : ℝ × Space => z.2) (cone v) (𝓝 v) := tendsto_snd
    filter_upwards [p.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz
    rw [add_sub_cancel_left,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)
  have u : Tendsto (fun z : ℝ × Space => f z.2) (cone v) (𝓝 (f v)) :=
    f.continuous.continuousAt.tendsto.comp tendsto_snd
  have l := (j.trans_isBigO o).tendsto_div_nhds_zero.add u
  rw [zero_add] at l
  refine l.congr' ?_
  have a : Tendsto (fun z : ℝ × Space => z.1) (cone v) (𝓝[>] 0) := tendsto_fst
  filter_upwards [a.eventually self_mem_nhdsWithin] with z hz
  have p : 0 < z.1 := hz
  simp only [Function.comp_apply,e,sub_zero,add_sub_cancel_left,map_smul,smul_eq_mul]
  field_simp
  ring

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
