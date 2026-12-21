/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Continuity

/-! # Adjoint controls for the concrete circular orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Rotation
open Real MeasureTheory Set Filter Topology

local notation "x₁" => X 3 (5/2) omega 1 0
local notation "x₂" => X 3 (5/2) omega 0 1
local notation "y₁" => Y 3 (5/2) omega 1 0
local notation "y₂" => Y 3 (5/2) omega 0 1

/-- The first adjoint component, with positive flux rescaling omitted. -/
def adjoint (θ t : ℝ) := ∫ x in t..θ, weight 2 θ x * (x₁ x * y₂ t - x₂ x * y₁ t)

/-- The second adjoint component in the same normalization. -/
def adjointQ (θ t : ℝ) := ∫ x in t..θ, weight 2 θ x * (x₂ x * x₁ t - x₁ x * x₂ t)

private theorem aux {θ : ℝ} (ht : θ ∈ Ioo 0 π) (a b c d : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    ContinuousOn (fun t => ∫ x in t..θ, weight 2 θ x *
      (X 3 (5/2) omega a b x * f t - X 3 (5/2) omega c d x * g t)) (Icc (-θ) θ) ∧
    ∀ t ∈ Icc (-θ) θ, IntervalIntegrable (fun x => weight 2 θ x *
      (X 3 (5/2) omega a b x * f t - X 3 (5/2) omega c d x * g t)) volume t θ := by
  let H := fun a b x => weight 2 θ x * X 3 (5/2) omega a b x
  have l : -θ ≤ θ := by linarith [ht.1]
  have i (a b : ℝ) (t : ℝ) (h : t ∈ Icc (-θ) θ) :
      IntervalIntegrable (H a b) volume t θ := by
    apply (integrable_response 3 (5/2) omega a b θ ht).mono_set
    rw [uIcc_of_le h.2, uIcc_of_le l]
    exact Icc_subset_Icc_left h.1
  have p (a b : ℝ) : ContinuousOn (fun t => ∫ x in t..θ, H a b x) (Icc (-θ) θ) := by
    have hh := (intervalIntegral.continuousOn_primitive_interval'
      (integrable_response 3 (5/2) omega a b θ ht) right_mem_uIcc).neg
    rw [uIcc_of_le l] at hh
    exact hh.congr (fun t _ => intervalIntegral.integral_symm _ _)
  simp only [mul_sub, ← mul_assoc]
  constructor
  · apply ((p a b).mul hf.continuousOn |>.sub ((p c d).mul hg.continuousOn)).congr
    intro t h
    change (∫ x in t..θ, H a b x * f t - H c d x * g t) = _
    rw [intervalIntegral.integral_sub ((i a b t h).mul_const _) ((i c d t h).mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    rfl
  · exact fun t h => ((i a b t h).mul_const _).sub ((i c d t h).mul_const _)

/-- The first component is continuous up to the two mirrors. -/
theorem continuous_adjoint {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    ContinuousOn (adjoint θ) (Icc (-θ) θ) :=
  (aux ht 1 0 0 1 y₂ y₁ (by unfold Y u v; fun_prop) (by unfold Y u v; fun_prop)).1

/-- The second component is continuous up to the two mirrors. -/
theorem continuous_adjointQ {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    ContinuousOn (adjointQ θ) (Icc (-θ) θ) :=
  (aux ht 0 1 1 0 x₁ x₂ (by unfold X u v; fun_prop) (by unfold X u v; fun_prop)).1

/-- Near the right mirror the first adjoint component has a positive sign.
The determinant fixes the diagonal value before integration. -/
theorem adjoint_pos {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    ∀ᶠ t in 𝓝[<] θ, 0 < adjoint θ t := by
  let D (p : ℝ × ℝ) := x₁ p.1 * y₂ p.2 - x₂ p.1 * y₁ p.2
  have hD : Continuous D := by unfold D X Y u v; fun_prop
  have hdiag : D (θ,θ) = 1 :=
    determinant (show omega ≠ 0 by unfold omega; positivity) omega_sq θ
  have ev := hD.continuousAt.eventually (lt_mem_nhds
    (show (1:ℝ)/2 < D (θ,θ) by rw [hdiag]; norm_num))
  obtain ⟨ε, he, hd⟩ := Metric.eventually_nhds_iff.mp ev
  filter_upwards [Ioo_mem_nhdsLT ht.1, Ioo_mem_nhdsLT (show θ-ε < θ by linarith)]
    with t h1 h2
  have hi := (aux ht 1 0 0 1 y₂ y₁ (by unfold Y u v; fun_prop)
    (by unfold Y u v; fun_prop)).2 t ⟨by linarith [ht.1,h1.1],h1.2.le⟩
  have hpos : 0 < ∫ _ in t..θ, (4*π)⁻¹ * (1/2:ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h := sub_pos.mpr h1.2
    positivity
  refine hpos.trans_le (intervalIntegral.integral_mono_on_of_le_Ioo h1.2.le
    intervalIntegrable_const hi ?_)
  intro x hx
  have hdx : dist (x,t) (θ,θ) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith [h2.1, h1.2, hx.1, hx.2]
  have hlow := weight_lower (h1.1.trans hx.1).le hx.2 ht.2
  have hw : (4*π)⁻¹ ≤ weight 2 θ x := by
    have hp : 0 < π - x := by linarith [ht.2,hx.2]
    apply le_trans _ hlow
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 4*(π-x) by positivity) (show 4*(π-x) ≤ 4*π by linarith [h1.1,hx.1])
  exact mul_le_mul hw (show (1:ℝ)/2 < D (x,t) from hd hdx).le (by norm_num)
    (le_trans (by positivity) hw)

end PlasmaLean.Circular.Rotation
