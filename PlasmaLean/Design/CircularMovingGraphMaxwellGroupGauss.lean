/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupReal

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

variable {g : ℝ → State} {t : ℝ}


private theorem transfer {E : Type} [NormedAddCommGroup E] (F : ℝ × E → E) (h : Continuous F)
    (b : ∀ s x, ‖F (s,x)‖ = ‖x‖) {f : ℝ → E} (c : IntervalIntegrable f volume 0 t) :
    IntervalIntegrable (fun s => F (-s,f s)) volume 0 t := by
  have hm : AEStronglyMeasurable f (volume.restrict (uIoc 0 t)) :=
    (intervalIntegrable_iff.mp c).aestronglyMeasurable
  have hn : AEStronglyMeasurable (fun s : ℝ => -s) (volume.restrict (uIoc 0 t)) :=
    continuous_neg.aestronglyMeasurable
  exact c.mono_fun (h.comp_aestronglyMeasurable (hn.prodMk hm))
    (Eventually.of_forall fun s => (b (-s) (f s)).le)

theorem back_int (c : IntervalIntegrable g volume 0 t) :
    IntervalIntegrable (fun s => free (-s) (g s)) volume 0 t := by
  exact transfer _ free_joint (fun s x => (free s).norm_map x) c

theorem duhamel_int (u : State) (c : IntervalIntegrable g volume 0 t) :
    forced u g t = free t u + ∫ s in (0:ℝ)..t, free (t-s) (g s) := by
  unfold forced interaction
  rw [map_add]
  congr 1
  simp_rw [sub_eq_add_neg,group]
  exact ((free t).toContinuousLinearMap.intervalIntegral_comp_comm (back_int c)).symm

theorem forced_real {u : State} (h : RealState u) (c : IntervalIntegrable g volume 0 t)
    (r : ∀ᵐ s, RealState (g s)) : RealState (forced u g t) := by
  apply free_real
  rw [real_iff,interaction,map_add,(real_iff u).mp h,
    ← conjugate.intervalIntegral_comp_comm (back_int c)]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [r] with s hs _
  exact (real_iff _).mp (free_real hs _)

theorem stationary {v : State} (e : Graph v 0) (s : ℝ) : free s v = v := by
  have h (r : ℝ) := e.derivative r
  simp only [map_zero] at h
  exact (is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv) s 0).trans (free_zero v)

theorem gauss (u : State) (c : IntervalIntegrable g volume 0 t) {v : State} (e : Graph v 0) :
    inner ℂ v (forced u g t) = inner ℂ v u + ∫ s in (0:ℝ)..t, inner ℂ v (g s) := by
  have p (r : ℝ) (w : State) : inner ℂ v (free r w) = inner ℂ v w := by
    simpa only [stationary e r] using (free r).inner_map_map v w
  rw [forced,p,interaction,inner_add_right]
  congr 1
  change innerSL ℂ v _ = _
  rw [← (innerSL ℂ v).intervalIntegral_comp_comm (back_int c)]
  exact intervalIntegral.integral_congr fun r _ => p (-r) (g r)

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
