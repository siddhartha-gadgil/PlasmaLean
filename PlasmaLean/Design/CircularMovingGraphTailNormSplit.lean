/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFloorMoment

/-! # Moment interpolation by a velocity cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Tail
open Fields Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

def energy (f : Space → ℝ) := ∫ v, ‖v‖^2*f v
def mass (f : Space → ℝ) := ∫ v, f v
def current (f : Space → ℝ) := ∫ v, ‖v‖*f v
def outside (R : ℝ) (f : Space → ℝ) := ∫ v in (closedBall (0 : Space) R)ᶜ, f v
def C := volume.real (ball (0 : Space) 1)+1

structure Slice (F : ℝ) (f : Space → ℝ) : Prop where
  cap : ∀ᵐ v ∂volume, 0 ≤ f v ∧ f v ≤ F
  meas : AEStronglyMeasurable f volume
  fin : Integrable (fun v => ‖v‖^2*f v)

variable {f : Space → ℝ} {F R : ℝ}
namespace Slice
variable (s : Slice F f)
include s

theorem pos : 0 ≤ energy f :=
  integral_nonneg_of_ae (s.cap.mono fun _ h => mul_nonneg (sq_nonneg _) h.1)

private theorem major (r : ℝ) (pr : 0 < r) :
    ∃ g : Space → ℝ, Integrable g ∧
    (∫ v, g v) = r^5*F*volume.real (ball (0 : Space) 1)+energy f ∧
    ∀ᵐ v ∂volume, r^2*f v ≤ g v ∧ r*(‖v‖*f v) ≤ g v := by
  let b := (closedBall (0 : Space) r).indicator (fun _ => r^2*F)
  have i : Integrable b := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)
  refine ⟨_,i.add s.fin,?_,?_⟩
  · rw [integral_add' i s.fin]
    unfold b energy
    rw [integral_indicator_const _ measurableSet_closedBall,Measure.addHaar_real_closedBall _ _ pr.le,
      smul_eq_mul]
    simp only [Space,finrank_euclideanSpace_fin]
    ring
  filter_upwards [s.cap] with v hv
  simp only [Pi.add_apply,b]
  by_cases h : v ∈ closedBall (0 : Space) r
  · rw [indicator_of_mem h]
    rw [mem_closedBall,dist_zero_right] at h
    have e := mul_le_mul_of_nonneg_left hv.2 (sq_nonneg r)
    exact ⟨e.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hv.1)),
      le_trans (b:=r^2*f v) (by rw [← mul_assoc,sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h pr.le) hv.1)
        (e.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hv.1)))⟩
  rw [indicator_of_notMem h,zero_add]
  rw [mem_closedBall,dist_zero_right] at h
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pr.le (le_of_not_ge h) 2) hv.1,
    by rw [← mul_assoc,sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_not_ge h) (norm_nonneg _)) hv.1⟩

theorem integrable : Integrable f ∧ Integrable (fun v => ‖v‖*f v) := by
  obtain ⟨g,i,_,m⟩ := s.major 1 zero_lt_one
  refine ⟨i.mono' s.meas ?_, i.mono' (by exact (by fun_prop : Continuous (fun v : Space => ‖v‖)).aestronglyMeasurable.mul s.meas) ?_⟩
  · filter_upwards [s.cap,m] with v h e
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    simpa using e.1
  · filter_upwards [s.cap,m] with v h e
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) h.1)]
    simpa using e.2

theorem split (r : ℝ) (pr : 0 < r) :
    r^2*mass f ≤ r^5*F*volume.real (ball (0 : Space) 1)+energy f ∧
    r*current f ≤ r^5*F*volume.real (ball (0 : Space) 1)+energy f := by
  obtain ⟨g,i,e,m⟩ := s.major r pr
  rw [← e,mass,current,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (s.integrable.1.const_mul _) i (m.mono fun _ h => h.1),
    integral_mono_ae (s.integrable.2.const_mul _) i (m.mono fun _ h => h.2)⟩

end Slice

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Tail
