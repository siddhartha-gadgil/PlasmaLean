/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMesh
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialMix
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFrequency

/-! # Spatial partition and momentum derivatives of the mixed radial trial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Pulse.Exterior
namespace Streaming
variable {R C h A Q B t : ℝ} {S : Finset Space} {g : Space → Space → ℝ}
    {Y : Space → Pulse.Exterior.Profile} {x p : Space}
    (m : Mesh R h S g C)
    (sm : ∀ j i, ContDiff ℝ 1 (Y j i))

theorem path (x v : Space) :
    HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem along {f : Space → ℝ} (d : Differentiable ℝ f) (x v : Space) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 := by
  have h := (d (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (path x v)
  simpa [Function.comp_def] using h

include m in
theorem cancel (p : ‖x‖ < R+1) (v : Space) :
    ∑ j ∈ S, fderiv ℝ (g j) x v = 0 := by
  have e : (fun s : ℝ => ∑ j ∈ S, g j (x + s • v)) =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := by
    have l : ‖x + (0:ℝ) • v‖ < R+1 := by simpa using p
    filter_upwards [(path x v).continuousAt.norm.eventually (gt_mem_nhds l)] with s h
    exact m.one _ h
  exact (HasDerivAt.fun_sum (A:=fun j (s:ℝ) => g j (x + s • v))
    (fun j a => along ((m.smooth j a).differentiable one_ne_zero) x v)).unique
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq e)

include m sm in
theorem slope (u : RadialTrial (mix S g Y)) (t : ℝ) (x : Space) (i : Fin 6)
    (p v q : Space) :
    fderiv ℝ (mix S g Y i) (t,x,p) (0,v,q) =
      ∑ j ∈ S, (fderiv ℝ (g j) x v * Y j i (t,p) +
        g j x * fderiv ℝ (fun z => Y j i (t,z)) p q) := by
  let c := fun s : ℝ => (t,x + s • v,p + s • q)
  have h : HasDerivAt c (0,v,q) 0 :=
    (hasDerivAt_const _ _).prodMk ((path x v).prodMk (path p q))
  have z := ((u.smooth i).differentiable one_ne_zero
    (c 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  simp only [Function.comp_def,c,zero_smul,add_zero,mix_apply] at z
  refine z.unique ?_
  apply HasDerivAt.fun_sum (A:=fun j (s:ℝ) => g j (x + s • v) * Y j i (t,p + s • q))
  intro j a
  have w : Differentiable ℝ (fun z => Y j i (t,z)) :=
    ((sm j i).differentiable one_ne_zero).comp
      (show Differentiable ℝ (fun z : Space => (t,z)) by fun_prop)
  simpa [Pi.mul_def] using! (along ((m.smooth j a).differentiable one_ne_zero) x v).mul (along w p q)

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
