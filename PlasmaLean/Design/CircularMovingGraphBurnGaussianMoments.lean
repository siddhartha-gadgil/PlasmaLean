/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnGaussianPair

/-! # The three full-Gaussian kernel moments in the burn calculation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

variable {d t T : ℝ}

def average (T : ℝ) (k : ℝ → ℝ) :=
  ∫ y in Ioi (0:ℝ), gammaWeight y*k (T*y)

theorem physical_density (hT : 0 < T) (k : ℝ → ℝ) :
    average T k = ∫ E in Ioi (0:ℝ), gammaWeight (E/T)/T*k E := by
  have e := integral_comp_mul_left_Ioi (fun E => gammaWeight (E/T)/T*k E) 0 hT
  simp only [mul_zero,mul_div_cancel_left₀ _ hT.ne',div_mul_eq_mul_div,integral_div,
    smul_eq_mul] at e
  unfold average
  field_simp at e
  simp_rw [div_mul_eq_mul_div,integral_div]
  field_simp
  exact e

theorem mean_energy (T : ℝ) :
    (∫ z in Ioi (0:ℝ), gammaWeight z * (T*z)) = 3*T/2 := by
  rw [← radial (fun z => T*z)]
  have e (v : Space) : gasMax 1 v * (T*‖v‖^2) = T*(‖v‖^2*gasMax 1 v) := by ring
  simp_rw [e,integral_const_mul,gasMax_energy (show (0:ℝ)<1 by norm_num)]
  ring

theorem relative_average (hd : 0 < d) (ht : 0 < t) (hT : 0 < T) (k : ℝ → ℝ) :
    (∫ p, incoming d t T p*k (relative d t p)) = average T k := by
  simpa only [mul_one,gamma_mass,average] using factor hd ht hT k (fun _ => 1)

theorem mixed_average (hd : 0 < d) (ht : 0 < t) (hT : 0 < T) (k : ℝ → ℝ)
    (i : Integrable (fun p => incoming d t T p*(k (relative d t p)*relative d t p)))
    (j : Integrable (fun p => incoming d t T p*(k (relative d t p)*center d t p))) :
    (∫ p, incoming d t T p * (k (relative d t p)*(d*‖p.1‖^2+t*‖p.2‖^2))) =
      average T (fun E => k E*E) + average T k*(3*T/2) := by
  simp_rw [← kinetic_sum hd ht,mul_add]
  rw [integral_add i j,relative_average hd ht hT (fun E => k E*E),
    factor hd ht hT k (fun E => E),mean_energy]
  rfl

private theorem weighted_test {K : ℝ} {k : ℝ → ℝ} (mk : Measurable k)
    (bk : ∀ E, |k E| ≤ K) (g : Space × Space → ℝ)
    (i : Integrable (fun p => incoming d t T p * g p)) :
    Integrable (fun p => incoming d t T p*(k (relative d t p)*g p)) := by
  have c : Measurable (fun p => k (relative d t p)) :=
    mk.comp (by unfold relative; fun_prop)
  simp_rw [mul_left_comm (incoming d t T _)]
  apply (i.const_mul K).norm.mono'
    (c.aestronglyMeasurable.mul i.aestronglyMeasurable)
  apply ae_of_all
  intro p
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_right ((bk _).trans (le_abs_self _))
  positivity

/-- Full launch product, before either the launch or incident-energy cutoffs.
Here K can be any measurable bounded function of relative energy. -/
theorem kernel_moments (hd : 0 < d) (ht : 0 < t) (hT : 0 < T)
    {K : ℝ} {k : ℝ → ℝ} (mk : Measurable k) (bk : ∀ E, |k E| ≤ K) :
    (∫ p, incoming d t T p*k (relative d t p)) = average T k ∧
    (∫ p, incoming d t T p*k (relative d t p)^2) = average T (fun E => k E^2) ∧
    (∫ p, incoming d t T p*(k (relative d t p)*(d*‖p.1‖^2+t*‖p.2‖^2))) =
      average T (fun E => k E*E) + average T k*(3*T/2) := by
  refine ⟨relative_average hd ht hT k,relative_average hd ht hT (fun E => k E^2),
    mixed_average hd ht hT k (weighted_test mk bk _ ?_) (weighted_test mk bk _ ?_)⟩
  · have e := relative_average hd ht hT (fun E => E)
    unfold average at e
    rw [mean_energy] at e
    by_contra h
    rw [integral_undef h] at e
    linarith
  · have e := factor hd ht hT (fun _ => 1) (fun E => E)
    simp only [one_mul,mul_one,gamma_mass,mean_energy] at e
    by_contra h
    rw [integral_undef h] at e
    linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
