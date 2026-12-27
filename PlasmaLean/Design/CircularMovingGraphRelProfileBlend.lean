/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProfileCalibrate

/-! # Radial calibration of electron and helium profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

namespace Calibrated

variable (p : Calibrated) {u : ℝ}

/-- Density of the actual mixture, with the same convex coefficients as the controller. -/
def blend (hu : u ∈ Icc 13 31) : Profile (restEnergy Bosch.electron) 55 where
  density x := mix u (p.low.density x) (p.high.density x)
  window := by
    have w := p.low.window
    have h : WindowDensity (restEnergy Bosch.electron) 55 p.low.density :=
      ⟨w.smooth,w.radial,w.nonneg,fun x hx => w.cutoff x (by linarith only [hx])⟩
    exact (h.scale (by linarith [hu.2] : 0 ≤ 1-(u-13)/18)).add
      (p.high.window.scale (by linarith [hu.1] : 0 ≤ (u-13)/18))
  unit := by
    unfold mix
    rw [integral_add (p.low.window.integrable.const_mul _) (p.high.window.integrable.const_mul _),
      integral_const_mul,integral_const_mul,p.low.unit,p.high.unit]
    ring

theorem blend_mean (hu : u ∈ Icc 13 31) {F : ℝ → ℝ}
    (c : ∀ k, 0 ≤ k → ContinuousAt F k) :
    (p.blend hu).mean F = mix u (p.low.mean F) (p.high.mean F) := by
  have hm : 0 < restEnergy Bosch.electron := by linarith [mass_bounds.1]
  have cf : Continuous (fun x => F (shellK (restEnergy Bosch.electron) x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (c _ (shellK_nonneg _ x)).comp (shellK_smooth hm).continuous.continuousAt
  unfold Profile.mean
  simp only [blend,mix,add_mul,mul_assoc]
  rw [integral_add ((p.low.window.product cf).const_mul _)
    ((p.high.window.product cf).const_mul _),integral_const_mul,integral_const_mul]

theorem blend_values (hu : u ∈ Icc 13 31) :
    (p.blend hu).pressure = u ∧
    (p.blend hu).energy = mix u p.low.energy p.high.energy ∧
    (p.blend hu).velocity = mix u p.low.velocity p.high.velocity := by
  have hm : 0 < restEnergy Bosch.electron := by linarith [mass_bounds.1]
  refine ⟨?_,p.blend_mean hu (F := id) (fun _ _ => continuousAt_id),?_⟩
  · unfold Profile.pressure
    rw [p.blend_mean hu (fun _ hk => Profile.pressure_cont hm hk)]
    exact (congrArg₂ (mix u) p.lo p.hi).trans (mix_target u)
  apply p.blend_mean
  intro k hk
  unfold velocityAt
  fun_prop (disch := positivity)

theorem blend_floor (hu : u ∈ Icc 13 31) (floor : 16.74 < u) :
    10.4334 < 2/3*(p.blend hu).velocity := by
  have d := mix_deficit hu p.electrons.2.2.1 p.electrons.2.2.2
  rw [(p.blend_values hu).2.2]
  unfold mix at d ⊢
  linarith
end Calibrated

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
