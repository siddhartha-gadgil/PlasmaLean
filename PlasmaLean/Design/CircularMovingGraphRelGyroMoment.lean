/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroPower

/-! # Bounding the emitted power of an arbitrary radial window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro

variable {m cap : ℝ} (p : Profile m cap)

theorem pressure_integrable (hm : 0 < m) :
    Integrable (fun x => p.density x * pressureAt m (shellK m x)) :=
  p.window.product (continuous_iff_continuousAt.mpr fun x =>
    (Profile.pressure_cont hm (shellK_nonneg m x)).comp (shellK_smooth hm).continuous.continuousAt)

theorem proper_integrable :
    Integrable (fun x => p.density x * properSq m (shellK m x)) := by
  apply p.window.product
  simp_rw [momentum]
  fun_prop

theorem lower (hm : 0 < m) {u : ℝ} (hu : 0 ≤ u) (h : u ≤ p.pressure) :
    2 * (m+u)*u/m^2 ≤ p.mean (properSq m) := by
  have i := pressure_integrable p hm
  have j := p.window.integrable
  let A := 2*(m+2*u)/m^2
  let B := 2*u^2/m^2
  have cmp : ∀ x : Space, A*(p.density x * pressureAt m (shellK m x)) - B*p.density x ≤
      p.density x * properSq m (shellK m x) := by
    intro x
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (tangent hm (shellK_nonneg m x) u) (p.window.nonneg x))
    unfold A B
    ring
  have z := integral_mono ((i.const_mul A).sub (j.const_mul B)) (proper_integrable p) cmp
  simp only [Pi.sub_apply] at z
  rw [integral_sub (i.const_mul A) (j.const_mul B),integral_const_mul,integral_const_mul,
    p.unit] at z
  change A*p.pressure-B*1 ≤ p.mean (properSq m) at z
  have b : A*u ≤ A*p.pressure := mul_le_mul_of_nonneg_left h (by unfold A; positivity)
  refine le_trans (le_of_eq ?_) ((sub_le_sub b (le_refl (B*1))).trans z)
  unfold A B
  ring

theorem upper (hm : 0 < m) :
    p.mean (properSq m) ≤ 2*((m+cap)/m^2)*p.pressure := by
  let A := 2*((m+cap)/m^2)
  have i := pressure_integrable p hm
  unfold Profile.pressure Profile.mean
  rw [← integral_const_mul]
  apply integral_mono (proper_integrable p) (i.const_mul A)
  intro x
  by_cases h : cap ≤ shellK m x
  · simp [p.window.cutoff x h]
  have k := shellK_nonneg m x
  dsimp only
  rw [pressure_pair hm k,mul_left_comm]
  unfold A
  gcongr
  · exact mul_nonneg (p.window.nonneg x) (by unfold pressureAt; positivity)
  · exact (not_le.mp h).le

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
