/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripKernel

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {η T σ R : ℝ} {g : Space → ℝ}

def flag (σ η : ℝ) (x : ℝ × ℝ) : ℝ := if |x.1-σ*x.2| ≤ η then 1 else 0

theorem flag_meas (σ η : ℝ) : Measurable (flag σ η) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

theorem flag_nonneg (σ η : ℝ) (x : ℝ × ℝ) : 0 ≤ flag σ η x := by
  unfold flag
  split <;> norm_num

theorem width (h : |σ| = 1) (p : 0 < η) (t : ℝ) :
    Integrable (fun x => flag σ η (t,x)) ∧ (∫ x, flag σ η (t,x)) = 2*η := by
  have e : (fun x => flag σ η (t,x)) =
      (Icc (σ*t-η) (σ*t+η)).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp only [flag,indicator,mem_Icc,abs_le]
    apply if_congr _ rfl rfl
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with a|a <;> rw [a] <;>
      constructor <;> rintro ⟨l,j⟩ <;> constructor <;> linarith
  change Integrable (fun x => flag σ η (t,x)) ∧ (∫ x, (fun u => flag σ η (t,u)) x) = _
  rw [e]
  refine ⟨(integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc,?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul,mul_one,show σ*t+η-(σ*t-η)=2*η by ring,max_eq_left (by positivity)]

theorem flag_mass (h : |σ| = 1) (p : 0 < η) (a : 0 ≤ T) :
    Integrable (flag σ η) (Planar.slab T) ∧ (∫ x, flag σ η x ∂Planar.slab T) = T*(2*η) := by
  have m : Integrable (flag σ η) (Planar.slab T) := by
    apply (integrable_prod_iff (flag_meas _ _).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (width h p t).1,?_⟩
    simp_rw [Real.norm_of_nonneg (flag_nonneg _ _ _),(width h p _).2]
    exact integrable_const _
  refine ⟨m,?_⟩
  unfold Planar.slab at *
  rw [integral_prod _ m]
  simp_rw [(width h p _).2]
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left a,smul_eq_mul]

def floor (σ η : ℝ) (g : Space → ℝ) (x : Front.Phase) := flag σ η x.1 * g x.2

theorem floor_mass (h : |σ| = 1) (p : 0 < η) (a : 0 ≤ T)
    (m : IntegrableOn g (ball 0 R)) :
    Integrable (floor σ η g) (Front.region T R) ∧
      (∫ x, floor σ η g x ∂Front.region T R) = T*(2*η)*(∫ x in ball 0 R, g x) := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  obtain ⟨i,e⟩ := flag_mass h p a
  refine ⟨i.mul_prod m,?_⟩
  unfold floor Front.region
  rw [integral_prod_mul,e]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
