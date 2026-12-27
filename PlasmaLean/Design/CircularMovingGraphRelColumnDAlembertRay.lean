/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembertTime
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! # Observed Maxwell equations along moving observation rays -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

def axis : Space := coord 2

theorem ray (k : MaxwellGroup.Kernel) (U : MaxwellGroup.State) {g : ℝ → MaxwellGroup.State} (c : Continuous g)
    {t : ℝ} {X : ℝ → Space} {v : Space} (d : HasDerivAt X v t) :
    HasDerivAt (fun s => k.observe (forced U g s) (X s))
      (k.observe (g t) (X t) + curlFull (k.observe (forced U g t)) (X t) +
       fderiv ℝ (k.observe (forced U g t)) (X t) v) t := by
  let F := fun s => k.observe (forced U g s)
  let D := fun s x => k.observe (g s) x + curlFull (F s) x
  have ds : Continuous (fun z : ℝ × Space => fderiv ℝ (F z.1) z.2) :=
    (slope_joint k).comp (continuous_snd.prodMk ((forced_cont U c).comp continuous_fst))
  have cc (i : Fin 3) : Continuous (fun z : ℝ × Space => curlPart i (F z.1) z.2) :=
    block_cont.comp (continuous_const.prodMk (ds.clm_apply continuous_const))
  have cd : Continuous (Function.uncurry D) :=
    (k.observe_joint.comp (continuous_snd.prodMk (c.comp continuous_fst))).add
      (((cc 0).add (cc 1)).add (cc 2))
  have hd := hasStrictFDerivAt_uncurry_coprod (𝕜:=ℝ) (u:=(t,X t)) (f:=F)
    (f₁:=fun s x => (1 : ℝ →L[ℝ] ℝ).smulRight (D s x))
    (f₂:=fun s x => fderiv ℝ (F s) x)
    (Eventually.of_forall fun z => (k.time_derivative U c z.1 z.2).hasFDerivAt)
    (Eventually.of_forall fun z =>
      ((k.observe_smooth _).differentiable (by simp) _).hasFDerivAt)
    (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ MaxwellGroup.Fiber (1 : ℝ →L[ℝ] ℝ)).continuous.comp cd).continuousAt) ds.continuousAt
  have w := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk d)
  change HasDerivAt (fun s => F s (X s)) ((1 : ℝ) • D t (X t) + fderiv ℝ (F t) (X t) v) t at w
  rw [one_smul] at w
  exact w

@[simp] theorem axis_norm : ‖axis‖ = 1 := by simp [axis,coord]

theorem axis_curl (k : MaxwellGroup.Kernel) (V : MaxwellGroup.State)
    {R x : ℝ} (h : ∀ a ∈ closedBall (0 : Space) (R+1),
      k.observe V a = k.observe V (foot axis a)) (hx : |x| ≤ R) :
    curlFull (k.observe V) (x • axis) =
      block axis (fderiv ℝ (k.observe V) (x • axis) axis) := by
  have z (i : Fin 3) (hi : i ≠ 2) : curlPart i (k.observe V) (x • axis) = 0 := by
    let l := fun u : ℝ => x • axis + u • coord i
    have s : HasDerivAt l (coord i) 0 := by
      simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const (coord i)).const_add (x • axis)
    have t : l 0 ∈ ball (0 : Space) (R+1) := by
      simp [l,norm_smul]
      linarith
    have e : (k.observe V ∘ l) =ᶠ[𝓝 0] fun _ => k.observe V (foot axis (x • axis)) := by
      filter_upwards [s.continuousAt.eventually (isOpen_ball.mem_nhds t)] with u hu
      rw [Function.comp_apply,h _ (ball_subset_closedBall hu),show l u = _ from rfl,
        foot_shift (y:=u • coord i) _]
      simp [axis,coord,Ne.symm hi]
    have d := ((k.observe_smooth V).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ s
    have w := d.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
    simp only [l,zero_smul,add_zero] at w
    rw [curlPart,w]
    exact (blockL _).map_zero
  rw [curlFull,Pi.add_apply,Pi.add_apply,z 0 (by norm_num),z 1 (by norm_num),zero_add,zero_add]
  rfl

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
