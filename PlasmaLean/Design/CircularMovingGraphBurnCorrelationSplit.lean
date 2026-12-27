/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationProject

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


variable {h : Space → ℝ} {t : ℝ}

theorem mixMean_scaled (d : ℝ) (ht : t^2 ≤ 1) (x : Space) :
    mixMean t (fun y => d * centeredRadius y) x = d*(t^2*centeredRadius x) := by
  rw [show mixMean t (fun y => d * centeredRadius y) x =
      d * mixMean t (fun y => ‖y‖^2-3/2) x from integral_const_mul _ _,
    mixMean_quadratic ht]
  rfl

theorem correlation_scaled (d : ℝ) (ht : t^2 ≤ 1) :
    correlation (fun y => d * centeredRadius y) t = (3/2)*d^2*t^2 := by
  rw [correlation_mean]
  simp_rw [mixMean_scaled d ht,show ∀ x, d * centeredRadius x * (d * (t^2 * centeredRadius x)) =
    (d^2*t^2) * centeredRadius x ^ 2 from fun _ => by ring]
  rw [integral_const_mul,centeredRadius_var]
  ring

/-- Exact decomposition into constant, radial quadratic and orthogonal remainder. -/
theorem correlation_split (mh : Measurable h) (sh : Integrable (fun x => h x ^ 2) standard)
    (zero : ∫ x, h x ∂standard = 0)
    (orth : ∫ x, h x * centeredRadius x ∂standard = 0)
    (m d : ℝ) (ht : t^2 ≤ 1) :
    correlation (fun x => h x + d * centeredRadius x + m) t =
      correlation h t + (3/2)*d^2*t^2 + m^2 := by
  have hi := (memLp_two_iff_integrable_sq mh.aestronglyMeasurable).mpr sh
  have md : Measurable (fun y => d * centeredRadius y) := measurable_const.mul centeredRadius_meas
  have sd := (memLp_two_iff_integrable_sq md.aestronglyMeasurable).mp (centeredRadius_lp.const_mul d)
  have hi' : Integrable h standard := hi.integrable (by norm_num)
  have qi := centeredRadius_lp.integrable (by norm_num)
  have hq : MemLp (fun x => h x + d * centeredRadius x) 2 standard :=
    hi.add (centeredRadius_lp.const_mul d)
  have hq' := (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mp hq
  rw [correlation_add (f := fun x => h x + d * centeredRadius x) (mh.add md) hq' (measurable_const (a:=m)) (integrable_const _) ht,
    correlation_add mh sh md sd ht,correlation_scaled d ht]
  have e : (∫ x, h x * mixMean t (fun y => d * centeredRadius y) x ∂standard) = 0 := by
    simp_rw [mixMean_scaled d ht,show ∀ x, h x * (d * (t^2 * centeredRadius x)) =
      (d*t^2)*(h x * centeredRadius x) from fun _ => by ring]
    rw [integral_const_mul,orth,mul_zero]
  rw [e]
  simp only [correlation_mean,mixMean,integral_const,probReal_univ,one_smul,integral_mul_const,
    integral_add hi' (qi.const_mul d),integral_const_mul,centeredRadius_mean,zero]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
