/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelMoments

/-! # Full Gaussian comparison for the accepted relativistic channel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- The incident quadratic momentum energy of the two independent draws. -/
def X (θ : ℝ) (p : Space × Space) := energyAt θ p.1 + energyAt θ p.2

/-- Lower comparison kernel on the two Gaussian draws before truncation. -/
def minus (θ : ℝ) (p : Space × Space) := step lower (E₀ θ p)

/-- Upper comparison kernel on the two Gaussian draws before truncation. -/
def plus (θ : ℝ) (p : Space × Space) := step upper (E₀ θ p)

variable {θ : ℝ}

/-- The two Gaussian comparison functions are ordered, bounded and measurable. -/
theorem steps (θ : ℝ) : Measurable (minus θ) ∧ Measurable (plus θ) ∧
    ∀ p, minus θ p ∈ Icc 0 (plus θ p) ∧ plus θ p ≤ 16.8999999999 := by
  have m : Measurable (E₀ θ) := by unfold E₀ relative; fun_prop
  exact ⟨(step_measurable _).comp m,(step_measurable _).comp m,
    fun _ => ⟨step_order _,step_peak _⟩⟩

/-- Integrability of both comparison kernels under any finite measure. -/
theorem step_int (θ : ℝ) (μ : Measure (Space × Space)) [IsFiniteMeasure μ] :
    Integrable (minus θ) μ ∧ Integrable (plus θ) μ := by
  obtain ⟨ml,mu,b⟩ := steps θ
  refine ⟨Integrable.of_bound ml.aestronglyMeasurable 16.8999999999 ?_,
    Integrable.of_bound mu.aestronglyMeasurable 16.8999999999 ?_⟩
  · filter_upwards with p
    obtain ⟨⟨l,e⟩,u⟩ := b p
    rw [Real.norm_eq_abs,abs_of_nonneg l]
    exact e.trans u
  · filter_upwards with p
    obtain ⟨⟨l,e⟩,u⟩ := b p
    rw [Real.norm_eq_abs,abs_of_nonneg (l.trans e)]
    exact u

/-- Transfer arbitrary relative-energy tests to the common one-dimensional law. -/
theorem relative_int (pt : 0 < θ) (k : ℝ → ℝ) :
    (∫ p, k (E₀ θ p) ∂standard.prod standard) = average θ k := by
  have d : 0 < Bosch.D := by norm_num [Bosch.D]
  have t : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  exact (physical_integral d t pt (fun p => k (relative Bosch.D Bosch.Tm p))).trans
    (relative_average d t pt k)

/-- Affine split on the relative variable, justified panel by panel. -/
theorem affine (pt : 0 < θ) (a : ℝ) :
    average θ (fun x => step upper x*(x+a)) =
      average θ (fun x => step upper x*x) + average θ (step upper)*a := by
  rw [panel_sum pt upper (fun y x => y*(x+a)) (fun _ => by fun_prop) (fun _ => zero_mul _),
    panel_sum pt upper (fun y x => y*x) (fun _ => by fun_prop) (fun _ => zero_mul _),
    panel_sum pt upper (fun y _ => y) (fun _ => continuous_const) (fun _ => rfl),
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i := panel_int θ j (g := fun x => upper j*x) (by fun_prop)
  have k := panel_int θ j (g := fun _ => upper j) continuous_const
  rw [← integral_mul_const,← integral_add i (k.mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- The full incident energy averages as the relative part plus the
independent mean centre energy. -/
theorem incident_int (pt : 0 < θ) :
    (∫ p, plus θ p*X θ p ∂standard.prod standard) =
      average θ (fun x => step upper x*(x+3*θ/2)) := by
  have d : 0 < Bosch.D := by norm_num [Bosch.D]
  have t : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  have b (x : ℝ) : |step upper x| ≤ 16.8999999999 := by
    obtain ⟨l,u⟩ := step_order x
    rw [abs_of_nonneg (l.trans u)]
    exact step_peak x
  have a := (physical_integral d t pt (fun p =>
    step upper (relative Bosch.D Bosch.Tm p)*(Bosch.D*‖p.1‖^2+Bosch.Tm*‖p.2‖^2))).trans
      (kernel_moments d t pt (step_measurable upper) b).2.2
  have scale {m : ℝ} (hm : 0 < m) (v : Space) :
      m*‖(√(m/θ))⁻¹ • v‖^2 = energyAt θ v := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    unfold energyAt
    field_simp
  change (∫ p, plus θ p * (Bosch.D*‖(√(Bosch.D/θ))⁻¹ • p.1‖^2 +
    Bosch.Tm*‖(√(Bosch.Tm/θ))⁻¹ • p.2‖^2) ∂standard.prod standard) = _ at a
  simp_rw [scale d,scale t] at a
  exact a.trans (affine pt _).symm

/-- N-472 (K2), with all expectations on the same uncut Gaussian product. -/
theorem gaussian (ht : θ ∈ Icc (15:ℝ) 15.01) :
    let μ := standard.prod standard
    (⨆ p, plus θ p) < 16.9 ∧
    2.550009 < (∫ p, minus θ p ∂μ) ∧
    (∫ p, minus θ p ∂μ) ≤ (∫ p, plus θ p ∂μ) ∧
    (∫ p, plus θ p ∂μ) < 2.606081 ∧
    (∫ p, (plus θ p)^2 ∂μ) < 25.51 ∧
    (∫ p, plus θ p*X θ p ∂μ) < 180.675 ∧
    (∫ p, plus θ p*(E₀ θ p-48.5) ∂μ) < -3.97 := by
  have pt : 0 < θ := by linarith only [ht.1]
  obtain ⟨l,u,s,f,e⟩ := averages ht
  obtain ⟨i,j⟩ := step_int θ (standard.prod standard)
  exact ⟨lt_of_le_of_lt (ciSup_le fun p => ((steps θ).2.2 p).2) (by norm_num),
    l.trans_eq (relative_int pt (step lower)).symm,
    integral_mono i j (fun p => ((steps θ).2.2 p).1.2),
    (relative_int pt (step upper)).trans_lt u,
    (relative_int pt (fun x => (step upper x)^2)).trans_lt s,
    (incident_int pt).trans_lt f,
    (relative_int pt (fun x => step upper x*(x-48.5))).trans_lt e⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
