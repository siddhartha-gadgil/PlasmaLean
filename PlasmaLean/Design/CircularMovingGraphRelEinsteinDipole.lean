/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinPitchBound

/-! # The dipole angular average and an explicit opacity bound -/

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

namespace Dipole

/-- Normalized dipole weight on the observer cosine. This is the
low-speed circular-orbit pattern, with Doppler frequencies retained.
See e.g. https://doi.org/10.1088/1367-2630/accec1 equation (2). -/
def pattern (a : ℝ) := 3/8 * (1+a^2)
def angles := (volume.restrict (Ioc (-(1:ℝ)) 1)).withDensity
  (fun a => ENNReal.ofReal (pattern a))

theorem dipole : Observer angles := by
  constructor
  · have v : IntegrableOn pattern (Ioc (-1) 1) :=
      ((show Continuous pattern by unfold pattern; fun_prop).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    constructor
    rw [angles,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal v (ae_of_all _ fun _ => by unfold pattern; positivity),
      ← intervalIntegral.integral_of_le (by norm_num : -(1:ℝ) ≤ 1)]
    have e : (∫ a in (-(1:ℝ))..1, pattern a) = 1 := by
      unfold pattern
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        intervalIntegrable_const ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_pow,smul_eq_mul]
      norm_num
    rw [e,ENNReal.ofReal_one]
  apply (ae_withDensity_iff (show Measurable (fun a => ENNReal.ofReal (pattern a))
    by unfold pattern; fun_prop)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h _
  exact abs_le.mpr ⟨h.1.le,h.2⟩

theorem tested : Fundamental 1 (lines angles) ∧
    Doppler.Envelope (power angles) (ceiling angles) ∧ (ceiling angles).real univ = 24.4 :=
  ⟨dipole.fundamental,dipole.envelope,dipole.price⟩

open Kernel Radial Similarity

/-- Valid for every energy-independent observer distribution in the
model and every incident brightness with regular overlap. -/
theorem Observer.uniform {μ : Measure ℝ} (a : Observer μ) {x : Preparation} {u : ℝ}
    (z : Zone x u 1) {L t : ℝ} (g : Gradient x.p L) (h : t ∈ Icc 0 10)
    {θ J : ℝ → ℝ} (c : Doppler.Occupation θ) (j : Overlap (power μ) θ J)
    {b : ℝ} (p : 0 < b) :
    b * |returnPower (radiation b (power μ)) (light b 1 θ) (Gross.phase z 2 t)| ≤
      2.05e24 * L * stock (light b 1 θ) := by
  have y := a.envelope.scaled z g h c j p a.price.le
  have l := g.positive
  have n : 0 ≤ stock (light b 1 θ) := by
    rw [Similarity.energy p]
    exact mul_nonneg (by positivity) c.stock_nonneg
  exact y.trans (by linarith only [mul_nonneg l.le n])

end Dipole

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
