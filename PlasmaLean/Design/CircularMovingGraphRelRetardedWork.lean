/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedZero

/-! # Estimates for the launch and the Lorentz work on each incoming ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile}

theorem ray_uniform (pm : ∀ i, 0 < m i) (e : Smooth b) (C L S : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {K : Space → ℝ}, Integrable K → (∫ x, |K x|) ≤ 1 →
      ∀ {g : Total}, (∀ᵐ z ∂ν, ‖g z‖ ≤ C) →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0) →
      ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray, |moment (rayTest K t w (multiplier m b w)) s g| ≤ M := by
  obtain ⟨A,d,l⟩ := normal_bounds (c := 0) pm e (fun _ => continuous_const) L
  refine ⟨Species.μ.real (allSlots L) * (|C| * (|S| * A)),by positivity,?_⟩
  intro K ik nk g c off t s h w
  apply phase_bound ik nk ((t-s) • (w:Space)) (by positivity)
  · filter_upwards [off] with z v a
    rw [v a,zero_mul]
  filter_upwards [c] with z h₀ hx
  simp only [eval,rayTest,multiplier,norm_mul,Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at h₀
  exact (mul_le_mul (h₀.trans (le_abs_self C)) (mul_le_mul
    (mul_le_mul_of_nonneg_right (h.trans (le_abs_self S)) (abs_nonneg _))
    (l _ w _ hx).2.1 (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans (by ring_nf; exact le_rfl)

theorem work_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (C L S : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {K : Space → ℝ}, Integrable K → (∫ x, |K x|) ≤ 1 →
      ∀ {g : Total}, Box C g → (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0) →
      ∀ {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T) {H : ℝ} {D : Field},
      (∀ s x, ‖D.val s x‖ ≤ H) → ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray,
      |moment (work m q (E k p u) (B k p D u) K t w c (multiplier m b w)) s g| ≤
        M * size k p u H s := by
  obtain ⟨A,d,l⟩ := normal_bounds pm e cc L
  let U := A + A + |S| * (A * ‖q‖)
  have pu : 0 ≤ U := by unfold U; positivity
  refine ⟨Species.μ.real (allSlots L) * (|C| * U),by positivity,?_⟩
  intro K ik nk g c₀ off T k p u H D h t s hs w
  let R := size k p u H s
  have o : 1 ≤ R := size_one _ _ _ _ _
  have v : 0 ≤ R := zero_le_one.trans o
  rw [mul_assoc,mul_assoc]
  apply phase_bound ik nk ((t-s) • (w:Space)) (mul_nonneg (abs_nonneg _) (mul_nonneg pu v))
  · filter_upwards [off] with z z₀ a
    rw [z₀ a,zero_mul]
  filter_upwards [c₀] with z h₀ hx
  obtain ⟨α,β,γ⟩ := l z.2.1 w _ hx
  have r := force_size k p u (q := q) pm h z.2.1 s (z.1,z.2.2)
  have y := ((fderiv ℝ (normal m b z.2.1 w) z.2.2).le_opNorm _).trans
    (mul_le_mul γ r (norm_nonneg _) d)
  rw [Real.norm_eq_abs] at y
  rw [eval,work,multiplier,norm_mul,norm_mul,Real.norm_of_nonneg h₀.1,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine mul_le_mul (h₀.2.trans (le_abs_self C)) ((abs_sub _ _).trans ?_)
    (abs_nonneg _) (abs_nonneg _)
  rw [abs_mul]
  refine (add_le_add ((abs_add_le _ _).trans ((add_le_add α β).trans
    (le_mul_of_one_le_right (by positivity) o)))
    (mul_le_mul (hs.trans (le_abs_self _)) y (abs_nonneg _) (abs_nonneg _))).trans ?_
  change (A+A)*R + |S| * (A * (‖q‖ * R)) ≤ U * R
  unfold U
  exact le_of_eq (by ring)

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
