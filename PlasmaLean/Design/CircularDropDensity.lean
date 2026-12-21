/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropDyadic
public import PlasmaLean.Design.CircularDropPull
public import PlasmaLean.Design.CircularGapDensity

/-! # Density of pressure drops by inverse distortion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- Radius and inverse Lipschitz constant can vary with the shell. Only
their product relative to the shell scale needs to be bounded. -/
theorem drop_density {a γ C : ℝ} {w R D : ℝ → ℝ} {s : Set ℝ}
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1) (hc : 0 < C)
    (lim : Tendsto R (𝓝[>] 0) (𝓝[>] 0))
    (band : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ D h ∧ D h * R h ≤ C*h ∧
      (∀ t ∈ s ∩ Ioc (h/2) h, w t ∈ discarded a (R h) (γ/2) 3) ∧
      ∀ x ∈ Ioc (h/2) h, ∀ y ∈ Ioc (h/2) h, dist x y ≤ D h * dist (w x) (w y)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume (s ∩ Ioc 0 h) ≤ ENNReal.ofReal (ε*h) := by
  apply dyadic_density
  intro ε he
  have ev := lim.eventually (gap_density hp hg ha (by norm_num : 1+2 ≤ 3)
    (div_pos he hc))
  filter_upwards [ev,band] with h gap info
  obtain ⟨nn,bd,sub,inv⟩ := info
  let T := discarded a (R h) (γ/2) 3
  have inc : s ∩ Ioc (h/2) h ⊆ Ioc (h/2) h ∩ w ⁻¹' T :=
    fun _ ht => ⟨ht.2,sub _ ht⟩
  refine (measure_mono inc).trans ((pull_on w _ T nn inv).trans ?_)
  refine (mul_le_mul_right gap _).trans ?_
  rw [← ENNReal.ofReal_mul nn]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (ε/C)*(D h * R h) := by ring
    _ ≤ (ε/C)*(C*h) := mul_le_mul_of_nonneg_left bd (div_pos he hc).le
    _ = ε*h := by field_simp

end PlasmaLean.Circular.CoilControl
