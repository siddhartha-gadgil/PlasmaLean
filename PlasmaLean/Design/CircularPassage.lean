/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWinding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Passage bounds and power margins for a Maxwellian collision bath -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Passage

open Filter
open scoped Topology

def rate (s : ℝ) := (1 + Real.log s) / s

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [one_mul, add_zero, pow_one] at h
  have u : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold rate
  simpa only [ ← add_div, zero_add] using u.add h

/-- Each finite stopped sum of expected contact weights is controlled
by initial cutoff mass plus the integrated generator bound. -/
theorem stationary_bound {F : ℝ → ℕ → ℝ} {r B D : ℝ}
    (lim : ∀ t : ℝ, 0 < t → Tendsto (F t) atTop (𝓝 (t*r)))
    (est : ∀ t : ℝ, 0 < t → ∀ n, F t n ≤ B + t*D) : r ≤ D := by
  by_contra! bad
  obtain ⟨t,ht⟩ := exists_gt (max 0 (B/(r-D)))
  have tp := lt_of_le_of_lt (le_max_left _ _) ht
  have high := (div_lt_iff₀ (sub_pos.mpr bad)).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have low := le_of_tendsto (lim t tp) (Eventually.of_forall (est t tp))
  linarith

/-- Passage rate r per unit base time, inventory proportional to s⁴,
physical time per unit base time s². -/
def watts (I s r : ℝ) := I*s^4*r/s^2

theorem watts_limit {r : ℝ → ℝ} {C : ℝ}
    (bound : ∀ᶠ s in atTop, |r s| ≤ C*rate s) (I : ℝ) :
    Tendsto (fun s : ℝ => watts I s (r s) / s^2) atTop (𝓝 0) := by
  have h : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => C*rate s)
    · simpa only [Real.norm_eq_abs] using bound
    · simpa using rate_zero.const_mul C
  have hi : Tendsto (fun s => I*r s) atTop (𝓝 0) := by simpa using h.const_mul I
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold watts
  field_simp

open Heat Fusion DTPlasma

theorem with_passages {sv N M d Q f g : ℝ → ℝ} {V W r S : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (dep : ∀ᶠ s in atTop, 0.9 ≤ d s ∧ d s ≤ 1)
    (tn : Tendsto (fun s => N s / s^2) atTop (𝓝 0))
    (tm : Tendsto (fun s => M s / s^2) atTop (𝓝 0))
    (tq : Tendsto (fun s => Q s / s^2) atTop (𝓝 0))
    {C D : ℝ}
    (fc : ∀ᶠ s in atTop, |f s| ≤ C*rate s)
    (ge : ∀ᶠ s in atTop, |g s| ≤ D*rate s) (U Z I J : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ A B, ScaledSteady sv V W r S s U Z (N s + watts I s (f s))
      (M s + watts J s (g s)) (d s) A B ∧
      23*(A+B+Q s) < (dilate (core V) s).fusionPower sv 10 := by
  apply Winding.with_windings pv pw pr small area lo hi dep _ _ tq U Z
  · simpa only [zero_add, add_div] using tn.add (watts_limit fc I)
  · simpa only [zero_add, add_div] using tm.add (watts_limit ge J)

end PlasmaLean.Circular.Passage
