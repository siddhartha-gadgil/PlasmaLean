/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDistance

/-! # Estimating an L² error using only its squared derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}


theorem barrier {u : ℝ → ℝ} {K C t : ℝ}
    (k : 0 ≤ K) (c : 0 ≤ C) (s : 4*t*K ≤ 1)
    (p : 0 ≤ t) (n : ∀ z, 0 ≤ u z) (a : ContinuousOn u (Icc 0 t))
    (d : ∀ z ∈ Ioo 0 t, ∃ v, HasDerivAt (fun x => u x^2) v z ∧
      v ≤ 2*u z*(C+K*u z)) :
    u t ≤ 2*u 0+4*t*C := by
  obtain ⟨b,h,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p) a
  have z := m (show 0 ∈ Icc 0 t from ⟨le_rfl,p⟩)
  have u₀ := n 0
  have u₁ := n b
  refine (m (show t ∈ Icc 0 t from ⟨p,le_rfl⟩)).trans ?_
  rcases h.1.eq_or_lt with r|r
  · rw [← r]
    nlinarith [mul_nonneg p c]
  rcases u₁.eq_or_lt with e|e
  · rw [← e]
    positivity
  have i : Ioo 0 b ⊆ Ioo 0 t := Ioo_subset_Ioo_right h.2
  have f : DifferentiableOn ℝ (fun x => u x^2) (Ioo 0 b) :=
    fun y hy => (d y (i hy)).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨v,j,l⟩ := exists_deriv_eq_slope (fun x => u x^2) r
    ((a.mono (Icc_subset_Icc_right h.2)).pow 2) f
  obtain ⟨d',q,w⟩ := d v (i j)
  rw [q.deriv,sub_zero] at l
  have g : u v ≤ u b := m (Ioo_subset_Icc_self (i j))
  have h' : u b^2 - u 0^2 ≤ (2*u b*(C+K*u b))*t := by
    apply (div_le_iff₀ r).mp (l.ge.trans w) |>.trans
    have := n v
    gcongr
    exact h.2
  have y := mul_le_mul_of_nonneg_right s (sq_nonneg (u b))
  refine (mul_le_mul_iff_right₀ e).mp ?_
  nlinarith only [h',y,mul_le_mul_of_nonneg_left z u₀]

/-- Short-time L² stability against a C¹ compact spacetime test.
The constant K is the Lipschitz constant of the reaction alone. -/
theorem pulse_compare (r : Pulse a h m pm κ p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {K C t : ℝ} (k : 0 ≤ K) (b : 0 ≤ C) (small : 4*t*K ≤ 1) (ht : t ∈ Icc 0 T)
    (j : ∀ z ∈ Ioo 0 t, Bound (defect a ν₀ m (E κ p u) (B κ p D u) δ f χ z)
      (C+K*size (discrepancy f χ z))) :
    Bound (discrepancy f χ t) (2*size (discrepancy f χ 0)+4*t*C) := by
  obtain ⟨m,v,d⟩ := distance_variation r pd c s
  exact ⟨m t ht,barrier k b small ht.1 (fun _ => size_nonneg _)
    (v.mono (Icc_subset_Icc_right ht.2)) fun z hz =>
      d z (Ioo_subset_Ioo_right ht.2 hz) _ (j z hz)⟩

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
