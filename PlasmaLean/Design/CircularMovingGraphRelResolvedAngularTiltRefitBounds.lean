/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitClock
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitEnvelope

/-! # Transfer of a minimax quartic horizon through uniform energy errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
open Set Filter Topology Metric

variable {Y : ℝ → ℝ} {M H t η R p q ρ j : ℝ}

/-- A single fitted coefficient works throughout the pre-threshold interval.
It uses the limiting release value and the uniform error allowance alone. -/
def prescription (p ρ R η : ℝ) := (p+ρ)/(1+η)*R^2

theorem before (a : 0 < η) (b : η < 1) (h : 0 < R) (u : 0 < t) (i : 0 < ρ)
    (g : 3*ρ ≤ j) (w : |Y t / (R^2*t^4) - q| ≤ ρ)
    (l : (1-expanded η)*p+j ≤ q) (m : q ≤ p) :
    Accurate (Y t) (prescription p ρ R η) η t := by
  rw [accurate_iff h u, prescription,mul_div_cancel_right₀ _ (pow_pos h 2).ne',abs_le]
  have x := (expand_mem a b).1
  have e : (1+η)*((p+ρ)/(1+η)) = p+ρ := mul_div_cancel₀ _ (by positivity : 1+η ≠ 0)
  have v : (1-η)*((p+ρ)/(1+η)) = (1-expanded η)*(p+ρ) := by
    rw [← expand_id a,mul_assoc,e]
  obtain ⟨s,t₀⟩ := abs_le.mp w
  constructor
  · linarith only [v,s,l,g,i,mul_pos (a.trans x) i]
  linarith only [t₀,m,e]

theorem after (a : 0 < η) (b : η < 1) (h : 0 < R) (u : 0 < t) (i : 0 < ρ)
    (g : 3*ρ ≤ j) (w : |Y t / (R^2*t^4) - q| ≤ ρ)
    (l : q + j ≤ (1-expanded η)*p) (v : |M/R^2-p| ≤ ρ)
    (f : |M-H| ≤ η*H) : ¬ Accurate (Y t) H η t := by
  intro e
  rw [accurate_iff h u,abs_le] at e
  have x := expand_mem a b
  have r : M/R^2 ≤ (1+η)*(H/R^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp f).2]) (sq_nonneg _)
  have y := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr x.2.le)
  rw [← mul_assoc,expand_id a] at y
  have z := mul_le_mul_of_nonneg_left (abs_le.mp v).1 (sub_nonneg.mpr x.2.le)
  linarith only [e.1,y,z,g,l,(abs_le.mp w).2,i,mul_pos (a.trans x.1) i]

/-- The economics of refitting use only the two extrema on each prefix.
This form gives both optimized quantities with the same absolute tolerance. -/
structure Uniform (Y : ℝ → ℝ) (Φ : ℝ → ℝ) (R p k : ℝ) : Prop where
  valid : ∀ T ∈ Ioc (0:ℝ) 10, Valid Y T
  center : ∀ T ∈ Ioc (0:ℝ) 10, |midpoint Y T / R^2 - (p + Φ (R*T))/2| ≤ k
  error : ∀ T ∈ Ioc (0:ℝ) 10, |defect Y T - (p - Φ (R*T))/(p + Φ (R*T))| ≤ k

theorem uniform_of_ends {Φ : ℝ → ℝ} {k : ℝ} (o : 0 < k) (u : 0 < p)
    (a : ρ ≤ k) (b : 2*ρ ≤ k*p) (n : ∀ x, 0 ≤ Φ x)
    (f : ∀ T ∈ Ioc (0:ℝ) 10, Ends Y T R p (Φ (R*T)) ρ) :
    Uniform Y Φ R p k := by
  refine ⟨fun T t => (f T t).toValid,fun T t => (f T t).center.trans a,?_⟩
  intro T t
  have e := n (R*T)
  have i := add_pos_of_pos_of_nonneg u e
  exact ((f T t).error i).trans ((div_le_iff₀ i).mpr
    (b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right e) o.le)))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved.Onset.Relaxation.Refit
