/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarEssential

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- The exact angular ratio, with equality in the square comparison when
the signed normal speed equals the squared total speed. -/
theorem angle {u v a : ℝ} (e : a^2 + u^2 ≤ v^2) (pv : 0 ≤ v) (hv : v < 1) :
    |a| ≤ v / √(1-v^2) * (1-u) := by
  have pu : 0 ≤ 1-u := by nlinarith [sq_nonneg a]
  have d : 0 < 1-v^2 := by nlinarith
  have h : a^2*(1-v^2) ≤ (v*(1-u))^2 := by
    nlinarith [mul_le_mul_of_nonneg_right e d.le,sq_nonneg (u-v^2)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos_of_pos d)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rwa [mul_pow,sq_abs,sq_sqrt d.le]

theorem null_field (E B : Space) {σ : ℝ} (sg : σ = 1 ∨ σ = -1) :
    σ * cross E B 2 ≤ (‖E‖^2+‖B‖^2)/2 := by
  rw [show cross E B 2 = E 0 * B 1 - E 1 * B 0 from rfl]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
    Real.norm_eq_abs,sq_abs]
  rcases sg with rfl|rfl
  · nlinarith [sq_nonneg (E 0-B 1),sq_nonneg (E 1+B 0),sq_nonneg (E 2),sq_nonneg (B 2)]
  nlinarith [sq_nonneg (E 0+B 1),sq_nonneg (E 1-B 0),sq_nonneg (E 2),sq_nonneg (B 2)]

/-- The charged matter measure may include a sum over species; the velocity,
energy, and charge can vary over it. The scalar a can be any transverse
component of velocity. -/
theorem null_current {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (E B : Space) (v : α → Space) (a q K : α → ℝ) {C σ : ℝ}
    (pc : 0 ≤ C) (sg : σ = 1 ∨ σ = -1)
    (ie : Integrable (fun p => 1+K p) μ)
    (iffx : Integrable (fun p => v p 2*(1+K p)) μ)
    (sp : ∀ᵐ p ∂μ, ‖v p‖ < 1)
    (perp : ∀ᵐ p ∂μ, a p ^ 2 + (v p 2)^2 ≤ ‖v p‖^2)
    (kin : ∀ᵐ p ∂μ, |q p| *(‖v p‖ / √(1-‖v p‖^2)) ≤ C*(1+K p)) :
    |∫ p, q p*a p ∂μ| ≤ C*((‖E‖^2+‖B‖^2)/2 + (∫ p, 1+K p ∂μ) -
      σ*(cross E B 2 + ∫ p, v p 2*(1+K p) ∂μ)) := by
  have cost : Integrable (fun p => C*((1+K p)-σ*(v p 2*(1+K p)))) μ :=
    (ie.sub (iffx.const_mul σ)).const_mul C
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le cost ?_).trans ?_
  · filter_upwards [sp,perp,kin] with p h e k
    have u : a p^2 + (σ * v p 2)^2 ≤ ‖v p‖^2 := by
      rcases sg with rfl|rfl <;> simpa using e
    have pos : 0 ≤ 1 - σ * v p 2 := by
      nlinarith [sq_nonneg (a p),norm_nonneg (v p)]
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (angle u (norm_nonneg _) h) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right k pos).trans_eq (by ring)
  rw [integral_const_mul,integral_sub ie (iffx.const_mul σ),integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ pc
  linarith [null_field E B sg]

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
