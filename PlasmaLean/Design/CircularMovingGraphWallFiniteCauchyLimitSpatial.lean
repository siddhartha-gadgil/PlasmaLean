/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitContinuity

/-! # Passing spatial differentiation through the mesh limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

namespace Family

variable (g : Family A f T C) {w : Word} {i : ι}

def approxGrad (i : ι) (w : Word) (t h : ℝ) (x : Space) :=
  gradient (fun a => jet (g.sample h t) i (a::w) x)

theorem spatial (i : ι) (hw : w.length ≤ 3) (ht : |t| < T) (x : Space) :
    HasFDerivAt (g.value i w t) (g.grad i w t x) x := by
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := fine)
    (g := g.value i w t) (g' := g.grad i w t)
    (f := fun h => jet (g.sample h t) i w) (f' := g.approxGrad i w t) ?_ ?_
    (Eventually.of_forall fun y => g.point i (by omega) ht y)
  · have a : Tendsto (fun p : ℝ × Space => g.approxGrad i w t p.1 p.2)
        (fine ×ˢ 𝓝 x) (𝓝 (g.grad i w t x)) :=
      g.grad_joint i hw ht tendsto_fst tendsto_const_nhds tendsto_snd
    have b : Tendsto (fun p : ℝ × Space => g.grad i w t p.2)
        (fine ×ˢ 𝓝 x) (𝓝 (g.grad i w t x)) := by
      have lim : Tendsto (fun p : ℝ × Space => (t,p.2)) (fine ×ˢ 𝓝 x) (𝓝 (t,x)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_snd
      have b := (g.grad_cts i hw ht x).tendsto.comp lim
      simp only [Function.comp_def,Function.uncurry_apply_pair] at b
      exact b
    rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε he
    have c := b.dist a
    rw [dist_self] at c
    exact c.eventually (gt_mem_nhds he)
  · filter_upwards [tendsto_fst.eventually g.grid] with z h
    exact jet_deriv (h.smooth _) i w _

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
