/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PlasmaLean.Design.CircularMovingGraphRelRetardedLight

/-! # Uniform strip bounds on retarded spheres -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {n : Space} {d t : ℝ}

theorem sphere_marginal (hn : ‖n‖ = 1) :
    sphereLaw.map (fun w : Ray => ⟪(w:Space),n⟫) =
    ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1) := by
  have : IsFiniteMeasure (ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1)) :=
    ⟨by rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ]; finiteness⟩
  apply Measure.ext_of_charFun
  ext1 a
  let f := fun x : ℝ => Complex.exp (↑⟪x,a⟫ * Complex.I)
  have c : Continuous f := by unfold f; fun_prop
  change (∫ x, f x ∂sphereLaw.map (fun w : Ray => ⟪(w:Space),n⟫)) =
    ∫ x, f x ∂(ENNReal.ofReal (2*π) • volume.restrict (Ioc (-1:ℝ) 1))
  rw [integral_map (by fun_prop) c.aestronglyMeasurable,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  simp_rw [real_inner_comm n _]
  rw [height n hn c,intervalIntegral.integral_of_le (by norm_num)]
  push_cast
  rfl

def strip (n : Space) (c t d : ℝ) : Set Ray := {w | |c + t * ⟪(w:Space),n⟫| ≤ d}

theorem strip_meas (n : Space) (c t d : ℝ) : MeasurableSet (strip n c t d) :=
  measurableSet_le (by fun_prop) measurable_const

theorem sphere_strip (hn : ‖n‖ = 1) (c : ℝ) (hd : 0 ≤ d) (ht : 0 < t) :
    t * sphereLaw.real (strip n c t d) ≤ 4*π*d := by
  let D := Icc ((-d-c)/t) ((d-c)/t)
  have eq : strip n c t d = (fun w : Ray => ⟪(w:Space),n⟫) ⁻¹' D := by
    ext w
    simp only [strip,mem_ofPred_eq,mem_preimage,D,mem_Icc,div_le_iff₀ ht,le_div_iff₀ ht,abs_le]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
  rw [eq,measureReal_def,← Measure.map_apply (by fun_prop) measurableSet_Icc,
    sphere_marginal hn,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),← measureReal_def,measureReal_restrict_apply measurableSet_Icc]
  have l : volume.real (D ∩ Ioc (-1) 1) ≤ volume.real D :=
    measureReal_mono inter_subset_left measure_Icc_lt_top.ne
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by positivity)) ht.le).trans ?_
  rw [volume_real_Icc,max_eq_left (sub_nonneg.mpr
    (div_le_div_of_nonneg_right (by linarith) ht.le))]
  exact le_of_eq (by field_simp; ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
