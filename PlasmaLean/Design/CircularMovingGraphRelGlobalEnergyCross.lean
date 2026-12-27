/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyWave

/-! # Static magnetic background and global work -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup




variable {u v w : State} {T : ℝ} {g : ℝ → State}

theorem static_force (d : Graph v w) (t : ℝ) :
    forced v (fun _ => -w) t = v := by
  have i := (free_cont w).intervalIntegrable (μ := volume) 0 t
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d.derivative s) i
  rw [free_zero] at q
  rw [duhamel v continuous_const]
  simp only [map_neg,intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun r => free r w) t,sub_self,sub_zero,q]
  abel

theorem sum_force (d : Graph v w) (i : Integrable g) (t : ℝ) :
    forced (u+v) (fun s => g s - w) t = forced u g t + v := by
  have e := forced_difference (u := u+v) (v := u)
    (g := fun s => g s - w) (j := g) (t := t)
    (i.intervalIntegrable.sub intervalIntegrable_const) i.intervalIntegrable
  simp only [add_sub_cancel_left,sub_right_comm (g _) w,sub_self,zero_sub,static_force d] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm ..)

theorem graph_work (d : Graph v w) (i : Integrable g) {t : ℝ} (ht : 0 ≤ t)
    (a : ∀ᵐ s ∂volume.restrict (Ioc 0 t), inner ℂ v (g s) = 0)
    (c : ∀ s ∈ Icc 0 t, inner ℂ (forced u g s) w = 0)
    (k : inner ℂ v w = 0) :
    ‖forced u g t + v‖^2 - ‖u+v‖^2 = ‖forced u g t‖^2 - ‖u‖^2 := by
  rw [← sum_force d i,energy_int (u+v) (g := fun s => g s - w)
    (i.intervalIntegrable.sub intervalIntegrable_const),energy_int u i.intervalIntegrable,
    intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [a,ae_restrict_mem measurableSet_Ioc] with s b h
  rw [sum_force d i,inner_sub_right,inner_add_left,inner_add_left,b,c s (Ioc_subset_Icc_self h),k]
  simp

theorem magnetic_orthogonal (v B : Space) :
    inner ℂ (magnetic v) (Bath.Burn.Rel.Flight.Species.electric B) = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,magnetic,Bath.Burn.Rel.Flight.Species.electric]

theorem magnetic_orthogonal_curl (v : Space) {B : Space → Space} (x : Space)
    (d : DifferentiableAt ℝ B x) :
    inner ℂ (magnetic v) (curlFull (magnetic ∘ B) x) = 0 := by
  simp only [curlFull,Pi.add_apply,curlPart,fderiv_comp x magnetic.differentiableAt d,
    magnetic.fderiv,ContinuousLinearMap.comp_apply]
  simp [PiLp.inner_apply,Fin.sum_univ_succ,block,magnetic]

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
