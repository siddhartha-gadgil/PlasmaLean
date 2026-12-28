/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedWork
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSplit

/-! # Split momentum estimate for Lorentz work on an incoming ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded.Tail

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile}

theorem work_bound (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (L S : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (K : Space → ℝ),
      ∀ {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T) {H : ℝ} {D : Field},
      (∀ s x, ‖D.val s x‖ ≤ H) → ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray,
      ∀ z : Phase, z.2.2 ∈ closedBall 0 L →
        ‖eval (work m q (E k p u) (B k p D u) K t w c (multiplier m b w)) s z‖ ≤
        |K (z.1 - (t-s) • (w:Space))| * (U * size k p u H s) := by
  obtain ⟨A,d,l⟩ := normal_bounds pm e cc L
  let U := A + A + |S| * (A * ‖q‖)
  have pu : 0 ≤ U := by unfold U; positivity
  refine ⟨U,pu,?_⟩
  intro K T k p u H D h t s hs w z hx
  let R := size k p u H s
  have o : 1 ≤ R := size_one _ _ _ _ _
  obtain ⟨α,β,γ⟩ := l z.2.1 w _ hx
  have r := force_size k p u (q := q) pm h z.2.1 s (z.1,z.2.2)
  have y := ((fderiv ℝ (normal m b z.2.1 w) z.2.2).le_opNorm _).trans
    (mul_le_mul γ r (norm_nonneg _) d)
  rw [Real.norm_eq_abs] at y
  rw [eval,work,multiplier,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((abs_add_le _ _).trans ((add_le_add α β).trans
    (le_mul_of_one_le_right (by positivity) o)))
    (mul_le_mul (hs.trans (le_abs_self _)) y (abs_nonneg _) (abs_nonneg _))).trans ?_
  change (A+A)*R + |S| * (A * (‖q‖ * R)) ≤ U * R
  unfold U
  exact le_of_eq (by ring)

theorem work_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (C A S : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L ≥ A, ∃ N : ℝ, 0 ≤ N ∧
      ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K → (∫ x, |K x|) ≤ 1 →
      ∀ {g : Total}, Box C g → (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0) →
      ∀ {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T) {H : ℝ} {D : Field},
      (∀ s x, ‖D.val s x‖ ≤ H) → ∀ t s : ℝ, |t-s| ≤ S → ∀ w : Ray,
      |moment (work m q (E k p u) (B k p D u) K t w c (multiplier m b w)) s g| ≤
        M * size k p u H s + (N * size k p u H s) * probe A g K ((t-s) • (w:Space)) := by
  obtain ⟨U,pu,low⟩ := work_bound pm q e cc A S
  refine ⟨Species.μ.real (allSlots A) * (|C| * U),by positivity,?_⟩
  intro L _
  obtain ⟨N,pn,high⟩ := work_bound pm q e cc L S
  refine ⟨N,pn,?_⟩
  intro K ck hk nk g box off T k p u H D h t s hs w
  have ps : 0 ≤ size k p u H s := zero_le_one.trans (size_one ..)
  have bg : ∀ᵐ z ∂ν, ‖g z‖ ≤ C := by
    filter_upwards [box] with z b
    exact (Real.norm_of_nonneg b.1).trans_le b.2
  rw [moment,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (split_cost ck.continuous hk nk (mul_nonneg pu ps) (mul_nonneg pn ps) bg off
    (low K k p u h t s hs w) (high K k p u h t s hs w)).trans ?_
  exact le_of_eq (by ring)

end Retarded.Tail

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
