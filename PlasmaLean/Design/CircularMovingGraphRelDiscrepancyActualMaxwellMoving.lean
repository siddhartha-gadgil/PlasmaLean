/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSolution
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCropped
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar

/-! # Moving tests in the Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {v w d g : ℝ → MaxwellGroup.State} {t : ℝ}

private theorem free_slope (v : ℝ → MaxwellGroup.State) (t s : ℝ) :
    MaxwellGroup.free (-s) (_root_.slope v t s) +
      _root_.slope (fun u => MaxwellGroup.free (-u) (v t)) t s =
      _root_.slope (fun u => MaxwellGroup.free (-u) (v u)) t s := by
  rw [slope_def_module,slope_def_module,slope_def_module]
  have hs (a : ℝ) (y : MaxwellGroup.State) :
      MaxwellGroup.free (-s) (a • y) = a • MaxwellGroup.free (-s) y :=
    ((MaxwellGroup.free (-s)).toLinearMap.restrictScalars ℝ).map_smul a y
  rw [hs,map_sub,← smul_add]
  rw [sub_add_sub_cancel]

private theorem inner_ac {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    {u v : ℝ → E} (a : AbsolutelyContinuousOnInterval u 0 t)
    (b : AbsolutelyContinuousOnInterval v 0 t) :
    AbsolutelyContinuousOnInterval (fun s => inner ℂ (u s) (v s)) 0 t := by
  have c : ContDiff ℝ 1 (fun p : E × E => inner ℂ p.1 p.2) :=
    contDiff_fst.inner ℂ contDiff_snd
  have h := (a.prodMk b).comp_of_contDiffAt (φ := fun p => inner ℂ p.1 p.2)
    (fun _ _ => c.contDiffAt)
  rw [Function.comp_def] at h
  exact h

private theorem reversing {u w : MaxwellGroup.State} (j : Graph u w) (t : ℝ) :
    HasDerivAt (fun s => MaxwellGroup.free (-s) u) (-MaxwellGroup.free (-t) w) t := by
  have k := (j.derivative (-t)).scomp t (hasDerivAt_id' t).neg
  simp only [one_smul,neg_smul] at k
  exact k

private theorem joint_limit {X : Type} [TopologicalSpace X] {f : ℝ × X → X}
    {x : X} {z : ℝ → X} (c : Continuous f) (h : Tendsto z (𝓝[≠] t) (𝓝 x)) :
    Tendsto (fun s => f (-s,z s)) (𝓝[≠] t) (𝓝 (f (-t,x))) := by
  have m : Tendsto (fun s : ℝ => -s) (𝓝[≠] t) (𝓝 (-t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.neg).tendsto t)
  exact (c.tendsto (-t,x)).comp (m.prodMk_nhds h)

private theorem slope_limit (h : HasDerivAt v (d t) t) :
    Tendsto (fun s => MaxwellGroup.free (-s) (_root_.slope v t s))
      (𝓝[≠] t) (𝓝 (MaxwellGroup.free (-t) (d t))) := by
  exact joint_limit free_joint (hasDerivAt_iff_tendsto_slope.mp h)

theorem moving_derivative (h : HasDerivAt v (d t) t) (j : Graph (v t) (w t)) :
    HasDerivAt (fun s => MaxwellGroup.free (-s) (v s))
      (MaxwellGroup.free (-t) (d t - w t)) t := by
  have k := reversing j t
  have z := slope_limit h
  rw [hasDerivAt_iff_tendsto_slope,map_sub,sub_eq_add_neg]
  refine (z.add (hasDerivAt_iff_tendsto_slope.mp k)).congr ?_
  exact free_slope v t

structure Moving (v d w : ℝ → MaxwellGroup.State) : Prop where
  time : ∀ t, HasDerivAt v (d t) t
  graph : ∀ t, Graph (v t) (w t)
  cont : Continuous d
  curls : Continuous w

namespace Moving
variable (a : Moving v d w)
include a

theorem smooth :
    ContDiff ℝ 1 (fun s => MaxwellGroup.free (-s) (v s)) := by
  have h (s) := moving_derivative (a.time s) (a.graph s)
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (h s).differentiableAt,?_⟩
  rw [funext (fun s => (h s).deriv)]
  exact free_joint.comp₂ (continuous_id.neg : Continuous (fun s : ℝ => -s)) (a.cont.sub a.curls)

theorem pairing_ac (u : MaxwellGroup.State) (i : IntervalIntegrable g volume 0 t) :
    AbsolutelyContinuousOnInterval (fun s => inner ℂ (forced u g s) (v s)) 0 t := by
  have h : AbsolutelyContinuousOnInterval (interaction u g) 0 t :=
    primitive_ac (back_int i) u
  have b : AbsolutelyContinuousOnInterval (fun s => MaxwellGroup.free (-s) (v s)) 0 t :=
    a.smooth.contDiffOn.absolutelyContinuousOnInterval
  simp only [forced,MaxwellGroup.pairing]
  exact inner_ac h b

theorem integrated (u : MaxwellGroup.State) (i : IntervalIntegrable g volume 0 t) :
    inner ℂ (forced u g t) (v t) - inner ℂ u (v 0) =
      ∫ s in (0:ℝ)..t, inner ℂ (forced u g s) (d s - w s) + inner ℂ (g s) (v s) := by
  have z := a.pairing_ac u i
  have m : (∫ s in (0:ℝ)..t, inner ℂ (forced u g s) (d s - w s) + inner ℂ (g s) (v s)) =
      inner ℂ (forced u g t) (v t) - inner ℂ (forced u g 0) (v 0) := by
    apply z.integral_eq_sub_of_ae_hasDerivAt
    filter_upwards [(back_int i).ae_hasDerivAt_integral] with s hs mem
    have y := ((hs (uIoc_subset_uIcc mem) 0 left_mem_uIcc).const_add u).inner ℂ
      (moving_derivative (a.time s) (a.graph s))
    simp only [forced,MaxwellGroup.pairing]
    rw [(MaxwellGroup.free (-s)).inner_map_map] at y
    exact y
  rw [MaxwellGroup.initial] at m
  exact m.symm

end Moving

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
