/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinPitchLines

/-! # A numerical envelope on the pitch-weighted dipole spectrum -/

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
open Doppler

def base := ENNReal.ofReal 0.05 • volume.restrict (Ioc (-(244:ℝ)) 244)
def ceiling (μ : Measure ℝ) := (base.prod μ).map shift
def power (μ : Measure ℝ) := spectrum Radial.unit (lines μ)

instance finite : IsFiniteMeasure base := by
  constructor
  rw [base,smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem base_support : ∀ᵐ s ∂base, |s| ≤ 244 := by
  have m : ∀ᵐ s ∂volume.restrict (Ioc (-(244:ℝ)) 244), |s| ≤ 244 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => abs_le.mpr ⟨h.1.le,h.2⟩
  rw [ae_iff,base,smul_apply,ae_iff.mp m,smul_zero]

private theorem small {R : ℝ} (p : 0 < R) (v : R ≤ 244) :
    (powerFactor Radial.unit * R^2) * (3/(4*R)) ≤ 0.05 := by
  rw [powerFactor,Radial.unit_norm,one_pow,mul_one]
  have l : 510 ≤ mass := mass_bounds.1.le
  have m := mass_pos
  have j := mul_le_mul coefficient_range.2 v p.le (by norm_num)
  field_simp
  linarith only [j,pow_le_pow_left₀ (by norm_num) l 2]

theorem dominated {k : ℝ} (h : k ∈ Ioo (0:ℝ) 55) :
    ENNReal.ofReal (powerFactor Radial.unit*(k*(2*mass+k))) • pitch (momentumAt k) ≤ base := by
  let R := momentumAt k
  let C := powerFactor Radial.unit*R^2
  have u : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  have g := mass_pos
  have p := h.1
  have pc : 0 ≤ C := by unfold C powerFactor; positivity
  have e : k*(2*mass+k) = R^2 := (Real.sq_sqrt (by positivity)).symm
  have a := radius h
  have sub : Ioc (-R) R ⊆ Ioc (-(244:ℝ)) 244 := Ioc_subset_Ioc (neg_le_neg a.2) a.2
  rw [e]
  calc
    _ ≤ ENNReal.ofReal C • (ENNReal.ofReal (3/(4*R)) • volume.restrict (Ioc (-R) R)) := by
      intro S
      exact mul_le_mul_right (bound a.1 S) _
    _ = ENNReal.ofReal (C*(3/(4*R))) • volume.restrict (Ioc (-R) R) := by
      rw [smul_smul,ENNReal.ofReal_mul pc]
    _ ≤ base := by
      intro S
      rw [base,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (small a.1 a.2))
        (Measure.restrict_mono_set volume sub S)

variable {μ : Measure ℝ}

theorem Observer.envelope (a : Observer μ) : Envelope (power μ) (ceiling μ) := by
  have := a.probability
  refine ⟨by unfold ceiling; infer_instance,?_,?_⟩
  · apply (ae_map_iff shift_meas.aemeasurable ?_).mpr
    · exact (a.product base_support).mono fun _ h => ⟨le_rfl,h⟩
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le (show Measurable (fun s : Shift => |s.2|) by fun_prop) measurable_const)
  intro k h
  have m : Measurable (fun s => freq s k) := by unfold freq denom; fun_prop
  rw [ceiling,Measure.map_map m shift_meas]
  have v := Measure.map_mono (Measure.prod_mono (dominated h) (le_refl μ)) (emission_meas k)
  rw [Measure.prod_smul_left,Measure.map_smul _ (emission_meas k).aemeasurable] at v
  exact v

theorem Observer.price (a : Observer μ) : (ceiling μ).real univ = 24.4 := by
  have := a.probability
  rw [Measure.real_def,ceiling,Measure.map_apply shift_meas MeasurableSet.univ,preimage_univ,
    ← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=μ),mul_one,base,smul_apply,
    Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end Dipole

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
