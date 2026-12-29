/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitCompact

/-! # A continuous spatial jet, with global space and time Lipschitz bounds -/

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

theorem value_estimate (i : ι) (hw : w.length ≤ 4) (ht : |t| < T) (hs : |s| < T)
    (x y : Space) :
    |g.value i w t x - g.value i w s y| ≤ C * |t-s| + 3*C*‖x-y‖ := by
  have j : w.length ≤ 5 := by omega
  refine le_of_tendsto_of_tendsto (((g.point i j ht x).sub (g.point i j hs y)).abs)
    ((((node_fixed t).sub (node_fixed s)).abs.const_mul C).add_const _) ?_
  filter_upwards [g.grid,node_inside tendsto_id (R := fun _ => t) tendsto_const_nhds ht,
    node_inside tendsto_id (R := fun _ => s) tendsto_const_nhds hs] with h z k l
  exact jet_estimate z g.cap.le l k i hw x y

theorem value_cts (i : ι) (hw : w.length ≤ 4) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (g.value i w)) (t,x) := by
  have a := (((continuous_fst : Continuous (Prod.fst : ℝ × Space → ℝ)).sub
    (continuous_const (y := t))).abs.const_mul C).add
    (((continuous_snd : Continuous (Prod.snd : ℝ × Space → Space)).sub
      (continuous_const (y := x))).norm.const_mul (3*C))
  have z := a.tendsto (t,x)
  change Tendsto (fun p : ℝ × Space => C*|p.1-t| + 3*C*‖p.2-x‖) _
    (𝓝 (C*|t-t| + 3*C*‖x-x‖)) at z
  simp only [sub_self,abs_zero,norm_zero,mul_zero,add_zero] at z
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [(continuous_fst.tendsto (t,x)).abs.eventually (gt_mem_nhds ht)] with p hp
  rw [Real.dist_eq]
  exact g.value_estimate i hw hp ht p.2 x

def grad (i : ι) (w : Word) (t : ℝ) (x : Space) :=
  gradient (fun a => g.value i (a::w) t x)

theorem grad_cts (i : ι) (hw : w.length ≤ 3) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (g.grad i w)) (t,x) :=
  gradient_cts.continuousAt.comp (f := fun z : ℝ × Space =>
    fun a => g.value i (a::w) z.1 z.2)
    (continuousAt_pi.mpr fun a => g.value_cts i (w := a::w) (by simp; omega) ht x)

theorem grad_joint {α : Type*} {l : Filter α} {H R : α → ℝ} {X : α → Space}
    (i : ι) (hw : w.length ≤ 3) (ht : |t| < T)
    (hh : Tendsto H l fine) (r : Tendsto R l (𝓝 t)) (y : Tendsto X l (𝓝 x)) :
    Tendsto (fun z => gradient (fun a => jet (g.sample (H z) (R z)) i (a::w) (X z))) l
      (𝓝 (g.grad i w t x)) :=
  (gradient_cts.tendsto _).comp (tendsto_pi_nhds.mpr fun a =>
    g.joint i (w := a::w) (by simp; omega) ht hh r y)

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
