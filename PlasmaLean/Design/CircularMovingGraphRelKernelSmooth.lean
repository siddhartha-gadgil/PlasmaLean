/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelSandwich

/-! # Smoothness of the gated relativistic reaction on all incident pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open scoped ContDiff
open Collision

/-- The center-frame energy depends smoothly on arbitrary lab momenta. -/
theorem energy_smooth : ContDiff ℝ ∞ energy := by
  have p : ContDiff ℝ ∞ (fun x : Space × Space => x.1+x.2) := contDiff_fst.add contDiff_snd
  have d := smooth_H (p := fun x : Space × Space => x.1) contDiff_const contDiff_fst
    (fun _ => positive.1)
  have t := smooth_H (p := fun x : Space × Space => x.2) contDiff_const contDiff_snd
    (fun _ => positive.2.1)
  have v : ContDiff ℝ ∞ (fun x => (labFrame x).W) := by
    apply (((d.add t).pow 2).sub (p.norm_sq ℝ)).sqrt
    intro x
    exact (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (labFrame x).lab_pos.le).mpr
      (pair_timelike x))).ne'
  exact v.sub contDiff_const

/-- The bare flux square root is away from zero wherever the physical relative
energy is positive. This claim does not require a compact incident cutoff. -/
theorem flux_radicand {p : Space × Space} (u : 0 < energy p) :
    0 < (H D p.1 * H T p.2 - ⟪p.1,p.2⟫)^2 - D^2*T^2 := by
  have h := (labFrame p).shell
  change (H D p.1+H T p.2)^2 = (labFrame p).W^2+‖p.1+p.2‖^2 at h
  rw [norm_add_sq_real] at h
  have q := (sq_lt_sq₀ M_pos.le (labFrame p).center_pos.le).mpr (sub_pos.mp u)
  unfold M at q
  have r : D*T < H D p.1 * H T p.2 - ⟪p.1,p.2⟫ := by
    linarith only [q,h,H_sq D p.1,H_sq T p.2]
  have j := mul_pos positive.1 positive.2.1
  rw [← mul_pow]
  exact sub_pos.mpr ((sq_lt_sq₀ j.le (j.trans r).le).mpr r)

/-- Smoothness of the bare flux at every positive relative energy. -/
theorem flux_smooth {p : Space × Space} (u : 0 < energy p) : ContDiffAt ℝ ∞ flux p := by
  have d := smooth_H (p := fun x : Space × Space => x.1) contDiff_const contDiff_fst
    (fun _ => positive.1)
  have t := smooth_H (p := fun x : Space × Space => x.2) contDiff_const contDiff_snd
    (fun _ => positive.2.1)
  have r := ((((d.mul t).sub (contDiff_fst.inner ℝ contDiff_snd)).pow 2).sub
    (contDiff_const (c := D^2*T^2))).contDiffAt (x := p)
  have den := mul_pos (H_pos positive.1 p.1) (H_pos positive.2.1 p.2)
  exact contDiffAt_const.mul ((r.sqrt (flux_radicand u).ne').fun_div
    (d.mul t).contDiffAt den.ne')

/-- Smooth cross section away from the zero endpoint. -/
theorem sigma_smooth (c : ℝ) {x : ℝ} (u : 0 < x) : ContDiffAt ℝ ∞ (sigma c) x := by
  have d := denominator_pos u.le u.le (by linarith)
  unfold sigma Bosch.numerator Bosch.gamow Bosch.denominator
  unfold Bosch.denominator at d
  fun_prop (disch := positivity)

/-- The relative gate removes the singular coincidence of the ungated factors.
The full physical rate is smooth globally. -/
theorem nuclear_smooth (c : ℝ) : ContDiff ℝ ∞ (nuclear c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases u : 0 < energy p
  · exact (gate_smooth.comp energy_smooth).contDiffAt.mul
      (((sigma_smooth c u).fun_comp p energy_smooth.contDiffAt).mul (flux_smooth u))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [energy_smooth.continuous.continuousAt.eventually
      (gt_mem_nhds (by linarith only [u] : energy p < 8.9))] with y hy
    rw [nuclear,gate_off (fun r => (not_lt_of_ge hy.le) r.1),zero_mul]

/-- The full cut reaction channel is smooth on every standardized momentum pair. -/
theorem kernel_smooth (c θ : ℝ) : ContDiff ℝ ∞ (kernel c θ) := by
  have p : ContDiff ℝ ∞ (momenta θ) := by
    unfold momenta scaled
    fun_prop
  have f : ContDiff ℝ ∞ (energyAt θ) := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have a := window_smooth.comp f
  exact ((a.comp contDiff_fst).mul (a.comp contDiff_snd)).mul ((nuclear_smooth c).comp p)

/-- Measurability needed by the depletion system and the reaction integrals. -/
theorem kernel_measurable (c θ : ℝ) : Measurable (kernel c θ) :=
  (kernel_smooth c θ).continuous.measurable

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
