/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyTrace

/-! # Differentiating the compact limit across launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

variable {F : Ω → Profile ι} (G : ∀ o, Limit.Family A (F o) T C) (p : Ultrafilter Ω)

theorem value_cts (i : ι) (hw : w.length ≤ 4) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (value G p i w)) (t,x) := by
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
  filter_upwards [(continuous_fst.tendsto (t,x)).abs.eventually (gt_mem_nhds ht)] with z hp
  rw [Real.dist_eq]
  exact value_estimate G p i hw hp ht z.2 x

def grad (i : ι) (w : Word) (t : ℝ) (x : Space) :=
  gradient (fun a => value G p i (a::w) t x)

theorem grad_cts (i : ι) (hw : w.length ≤ 3) (ht : |t| < T) (x : Space) :
    ContinuousAt (Function.uncurry (grad G p i w)) (t,x) :=
  gradient_cts.continuousAt.comp (f := fun z : ℝ × Space =>
    fun a => value G p i (a::w) z.1 z.2)
    (continuousAt_pi.mpr fun a => value_cts G p i (w := a::w) (by simp; omega) ht x)

theorem uniform_of_joint {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    {D : Ω → X → E} {L : X → E} {z : X}
    (c : ContinuousAt L z)
    (d : Tendsto (Function.uncurry D) (p.toFilter ×ˢ 𝓝 z) (𝓝 (L z))) :
    TendstoUniformlyOnFilter D L p.toFilter (𝓝 z) := by
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε he
  have e := (c.tendsto.comp tendsto_snd).dist d
  rw [dist_self] at e
  exact e.eventually (gt_mem_nhds he)

theorem spatial (i : ι) (hw : w.length ≤ 3) (ht : |t| < T) (x : Space) :
    HasFDerivAt (value G p i w t) (grad G p i w t x) x := by
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := p.toFilter)
    (g := value G p i w t) (g' := grad G p i w t)
    (f := fun o => (G o).value i w t) (f' := fun o => (G o).grad i w t) ?_
    (Eventually.of_forall fun z => (G z.1).spatial i hw ht z.2)
    (Eventually.of_forall fun y => point G p i (by omega) ht y)
  refine uniform_of_joint p ?_ ?_
  · have e := (grad_cts G p i hw ht x).comp (continuousAt_const.prodMk continuousAt_id)
    simpa only [Function.comp_def,Function.uncurry_apply_pair,id_eq] using e
  · have d : Tendsto
        (fun z : Ω × Space => fun a => (G z.1).value i (a::w) t z.2)
        (p.toFilter ×ˢ 𝓝 x) (𝓝 (fun a => value G p i (a::w) t x)) :=
      tendsto_pi_nhds.mpr fun a => joint G p i (w := a::w) (by simp; omega)
        ht tendsto_fst tendsto_const_nhds tendsto_snd
    exact (gradient_cts.tendsto _).comp d

end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
