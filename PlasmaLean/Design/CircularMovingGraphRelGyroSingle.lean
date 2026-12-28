/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroPitch
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTrace

/-! # Pitch-dependent classical synchrotron power on the electron law -/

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


open Kernel

variable {m cap : ℝ} (p : Profile m cap)

theorem cross_mean (hm : 0 < m) (B : Space) :
    (∫ v, ‖cross B v‖^2 ∂p.law) = (2/3)*‖B‖^2*(∫ v, ‖v‖^2 ∂p.law) := by
  have i : Integrable (fun v => ‖v‖^2) p.law := by
    refine .of_bound (by fun_prop) ((m+cap)^2) ?_
    filter_upwards [p.support] with v hv
    rw [norm_pow,norm_norm]
    gcongr
    exact ((shell_bounds hm v).1.trans (add_le_add le_rfl hv.2))
  have e (v : Space) : ‖cross B v‖^2 = ‖B‖^2 * ‖v‖^2 - ⟪B,v⟫^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    have coords (u w : Space) : ⟪u,w⟫ = u 0*w 0+u 1*w 1+u 2*w 2 := by
      simp [PiLp.inner_apply,Fin.sum_univ_three]
      ring
    simp only [coords]
    simp [cross,crossProduct]
    ring
  simp_rw [e]
  rw [integral_sub (i.const_mul _) (second_integrable p hm B),integral_const_mul]
  change ‖B‖^2 * (∫ v, ‖v‖^2 ∂p.law) - second p B = _
  rw [second_eq p hm B]
  ring

/-- Single particle loss in keV/s. B is measured in tesla and the
momentum in keV/c. Its perpendicular component enters quadratically. -/
def single (B v : Space) :=
  ((3/2)*coefficient epsVac / (restEnergy Bosch.electron)^2) * ‖cross B v‖^2

theorem isotropic_power (p : Profile (restEnergy Bosch.electron) 55) (B : Space) :
    (∫ v, single B v ∂p.law) = emission p * ‖B‖^2 := by
  have hm : 0 < restEnergy Bosch.electron := by linarith only [mass_bounds.1]
  unfold emission single
  rw [integral_const_mul,cross_mean p hm B,p.mean_eq]
  simp_rw [momentum]
  rw [integral_div]
  ring

variable {a : Preparation} {c t : ℝ} (x : Zone a c 1)

/-- Power of the SI electrons in the homogeneous core per initial
electron. This expression integrates the actual pitch-dependent law. -/
def observed (B : Space) (μ : Measure Space) := (∫ v, single B v ∂μ) / 10^20

theorem on_core (h : t ∈ Icc 0 10) (B : Space) :
    observed B (Gross.phase x 2 t) = gross x.control t * ‖B‖^2 := by
  rw [observed,Gross.phase_eq x 2 h,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity),gross_eq x.control h]
  change (10^20*(1:ℝ)) * (∫ v, single B v ∂(x.control.profile h).law) / 10^20 = _
  rw [isotropic_power]
  ring

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
