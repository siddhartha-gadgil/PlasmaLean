/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.ODE.Gronwall
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitDrift

/-! # A backwards Gronwall estimate with endpoint corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit


private theorem exponential_estimate {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  linarith

theorem shifted_gronwall {m K d u : ℝ} (k : 0 ≤ K) (p : 0 ≤ d) :
    gronwallBound m K (K*m+d) u + m ≤ (2*m+d*u) * Real.exp (K*u) := by
  rcases k.eq_or_lt with e|e
  · subst K
    simp only [gronwallBound_K0,zero_mul,zero_add,Real.exp_zero,mul_one]
    exact le_of_eq (by ring)
  rw [gronwallBound_of_K_ne_0 e.ne']
  dsimp only
  have h := mul_le_mul_of_nonneg_left (exponential_estimate (x:=K*u)) p
  field_simp
  linarith only [h]

variable {a b m K d T : ℝ} {f g : ℝ → ℝ}

private theorem reverse_derivative
    (p : ∀ s ∈ Icc a b, HasDerivWithinAt f (g s) (Icc a b) s)
    (t : ℝ) (i : t ∈ Ico (-b) (-a)) :
    HasDerivWithinAt (fun s => f (-s)) (-g (-t)) (Ici t) t := by
  have u := p (-t) ⟨by linarith only [i.2],by linarith only [i.1]⟩
  have j : MapsTo (fun r : ℝ => -r) (Icc (-b) (-a)) (Icc a b) :=
    fun r h => ⟨by linarith only [h.2],by linarith only [h.1]⟩
  have h := u.comp t (hasDerivAt_id' t).neg.hasDerivWithinAt j
  rw [mul_neg_one] at h
  exact h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE i.2)
    (Icc_subset_Icc i.1 le_rfl))

/-- The height at the hit vanishes, but its corrected value f need
only satisfy |f(b)| ≤ m. The same correction occurs in the drift. -/
theorem backward (o : a ≤ b) (dt : b-a ≤ T) (s : 0 ≤ m) (k : 0 ≤ K) (p : 0 ≤ d)
    (grad : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (bd : ∀ t ∈ Icc a b, |g t| ≤ K * |f t| + (K*m+d))
    (hit : |f b| ≤ m) :
    |f a| + m ≤ (2*m+d*T) * Real.exp (K*T) := by
  have r (t : ℝ) (i : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith only [i.2],by linarith only [i.1]⟩
  have c : ContinuousOn (fun s => f (-s)) (Icc (-b) (-a)) :=
    (show ContinuousOn f (Icc a b) from fun t i => (grad t i).continuousWithinAt).comp
      continuous_neg.continuousOn r
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ:=m) (K:=K) (ε:=K*m+d) c (reverse_derivative grad)
    (by simpa) (fun t i => by simpa using bd _ (r _ (Ico_subset_Icc_self i)))
    (-a) ⟨neg_le_neg o,le_rfl⟩
  rw [Real.norm_eq_abs,neg_neg,show -a - -b = b-a by ring] at h
  exact (add_le_add_left (h.trans ((gronwallBound_mono s (by positivity) k) dt)) m).trans
    (shifted_gronwall k p)

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
