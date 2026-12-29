/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRadial

/-! # Moving the energy derivative from radiation to the measured radial density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Radial

/-- Only the spectral overlap on the open kinetic window needs a
C¹ continuation. No derivative bounds on that continuation occur
in the estimates. -/
structure Overlap (P : ℝ → Measure ℝ) (θ J : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 J
  eq : ∀ k ∈ Ioo (0:ℝ) 55, J k = ∫ ν, θ ν ∂P k

variable {P : ℝ → Measure ℝ} {θ J : ℝ → ℝ} {r : ℝ}

def current (J : ℝ → ℝ) (r : ℝ) := energy r * r * J (kinetic r)

theorem current_smooth (c : ContDiff ℝ 1 J) : ContDiff ℝ 1 (current J) :=
  (smooth.mul contDiff_id).mul (c.comp (smooth.sub contDiff_const))

theorem state (h : 0 ≤ r) : states mass (kinetic r) = energy r * r := by
  have v : kinetic r * (2*mass+kinetic r) = r^2 := by
    unfold kinetic
    linarith only [energy_sq r]
  rw [states,v,Real.sqrt_sq h,kinetic,add_sub_cancel]

theorem Overlap.point (a : Overlap P θ J) (h : r ∈ Ioo 0 edge) :
    deriv (current J) r = r^2 * heating mass P θ (kinetic r) := by
  let g := fun y => states mass y * ∫ ν, θ ν ∂P y
  have w := between h
  have d : DifferentiableAt ℝ g (kinetic r) := by
    have c : DifferentiableAt ℝ (fun y => states mass y * J y) (kinetic r) := by
      have z : kinetic r * (2*mass+kinetic r) ≠ 0 := by
        have := mass_pos
        have := w.1
        positivity
      apply DifferentiableAt.mul _ (a.smooth.differentiable (by decide) _)
      unfold states
      fun_prop (disch := exact z)
    apply c.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds w.1 w.2] with k hk
    simp only [g,a.eq k hk]
  have k := d.hasDerivAt.comp r (derivative r)
  have e : current J =ᶠ[𝓝 r] g ∘ kinetic := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    rw [current,Function.comp_apply]
    unfold g
    rw [state hs.1.le,a.eq _ (between hs)]
  rw [(k.congr_of_eventuallyEq e).deriv,heating,state h.1.le]
  have y := energy_pos r
  have z := h.1
  change deriv g (kinetic r) * (r / energy r) =
    r^2 * (deriv g (kinetic r) / (energy r * r))
  field_simp

variable {cap : ℝ} (p : Profile mass cap)

/-- Exact integration by parts in radial momentum. At the outer
boundary the electron density vanishes. At the origin the phase
space factor vanishes. -/
theorem Overlap.parts (a : Overlap P θ J) (hc : cap ≤ 55) :
    p.mean (heating mass P θ) =
      -area * ∫ r in (0:ℝ)..edge, deriv (line p) r * current J r := by
  have h := line_smooth p
  have g := current_smooth a.smooth
  have f : (∫ r in (0:ℝ)..edge, line p r * (r^2*heating mass P θ (kinetic r))) =
      ∫ r in (0:ℝ)..edge, line p r * deriv (current J) r := by
    rw [intervalIntegral.integral_of_le edge_pos.le,intervalIntegral.integral_of_le edge_pos.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact congrArg (line p r * ·) (a.point hr).symm
  rw [radial_integral p hc,f,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun r _ => (h.differentiable (by decide) r).hasDerivAt)
      (fun r _ => (g.differentiable (by decide) r).hasDerivAt)
      ((h.continuous_deriv le_rfl).intervalIntegrable _ _)
      ((g.continuous_deriv le_rfl).intervalIntegrable _ _),vanishes p hc le_rfl,
    show current J 0 = 0 by simp [current]]
  ring

end Radial

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
