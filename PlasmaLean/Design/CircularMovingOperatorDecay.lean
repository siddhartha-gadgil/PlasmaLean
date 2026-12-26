/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingHalfDecay
public import PlasmaLean.Design.CircularMovingFrequencyOperator
public import PlasmaLean.Design.CircularMovingTranslatedEnergy

/-! # Decay from differentiating the translated energy operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace




namespace Frequency



variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem operator_decay (n : ℕ)
    {F G : ℝ → H →L[ℝ] H →L[ℝ] ℂ}
    (cf : ContDiffAt ℝ (↑(n+1 : ℕ)) F 0) (cg : ContDiffAt ℝ (↑(n+1 : ℕ)) G 0)
    (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : ℤ × ℤ) (x y : H) (a : ℂ),
      ‖x‖ ≤ L * Real.sqrt (R k 0) → ‖y‖ ≤ L * Real.sqrt (R l 0) →
      (fun t => F t x y) =ᶠ[𝓝 0] translate ((k.1:ℝ)-l.1) a →
      (fun t => G t x y) =ᶠ[𝓝 0] translate ((k.2:ℝ)-l.2) a →
      ‖a‖ * R k l ^ n ≤ C * min (R k 0) (R l 0) := by
  let M := ‖F 0‖ + ‖iteratedDeriv (n+1) F 0‖ + ‖iteratedDeriv (n+1) G 0‖
  have pm : 0 ≤ M := by unfold M; positivity
  refine ⟨3^(n+1) * (2*(M*L^2)),by positivity,?_⟩
  intro k l x y a hx hy ex ey
  have b {r : ℝ} (pr : 0 ≤ r) (hr : r ≤ M) :
      r * ‖x‖ * ‖y‖ ≤ (M*L^2) * (Real.sqrt (R k 0) * Real.sqrt (R l 0)) := by
    rw [mul_assoc]
    have h := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    exact (mul_le_mul hr h (by positivity) pm).trans_eq (by ring)
  apply half_decay n k l a (B := M*L^2) (by positivity)
  · have e : F 0 x y = a := by simpa [translate] using ex.eq_of_nhds
    rw [← e]
    exact (((F 0 x).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      ((F 0).le_opNorm x) (norm_nonneg _))).trans
        (b (norm_nonneg _) (by
          unfold M
          linarith [norm_nonneg (F 0),
            norm_nonneg (iteratedDeriv (n+1) F 0),norm_nonneg (iteratedDeriv (n+1) G 0)]))
  · rw [← ex.iteratedDeriv_eq (n+1)]
    exact (operator_bound_at cf x y).trans
      (b (norm_nonneg (iteratedDeriv (n+1) F 0)) (by
          unfold M
          linarith [norm_nonneg (F 0),
            norm_nonneg (iteratedDeriv (n+1) F 0),norm_nonneg (iteratedDeriv (n+1) G 0)]))
  · rw [← ey.iteratedDeriv_eq (n+1)]
    exact (operator_bound_at cg x y).trans
      (b (norm_nonneg (iteratedDeriv (n+1) G 0)) (by unfold M; exact le_add_of_nonneg_left (by positivity)))

theorem neumann_decay {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (n : ℕ) (Q : V →L[ℝ] V →L[ℝ] ℂ)
    {a c : ℝ → V →L[ℝ] V} {b d : ℝ → H →L[ℝ] V}
    (ca : ContDiffAt ℝ (↑(n+1 : ℕ)) a 0) (cb : ContDiffAt ℝ (↑(n+1 : ℕ)) b 0)
    (cc : ContDiffAt ℝ (↑(n+1 : ℕ)) c 0) (cd : ContDiffAt ℝ (↑(n+1 : ℕ)) d 0)
    (ia : (a 0).IsInvertible) (ic : (c 0).IsInvertible) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : ℤ × ℤ) (x y : H) (z : ℂ),
      ‖x‖ ≤ L * Real.sqrt (R k 0) → ‖y‖ ≤ L * Real.sqrt (R l 0) →
      (fun t => Q ((a t).inverse (b t x)) (b t y)) =ᶠ[𝓝 0] translate ((k.1:ℝ)-l.1) z →
      (fun t => Q ((c t).inverse (d t x)) (d t y)) =ᶠ[𝓝 0] translate ((k.2:ℝ)-l.2) z →
      ‖z‖ * R k l ^ n ≤ C * min (R k 0) (R l 0) :=
  operator_decay n (translatedForm_smooth Q ca cb ia) (translatedForm_smooth Q cc cd ic) L

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
