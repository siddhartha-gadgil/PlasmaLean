/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoSpin

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {χ U H ν J Q : Y → ℝ} {C : Fin 3 → Y → ℝ} {R : ℝ}

theorem spin_null (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (s : SpinFree χ)
    (u : ContDiff ℝ 1 U) (g : ∀ j, ContDiff ℝ 1 (C j)) :
    let W := fun x => ∑ j, (χ x * U x * rotation j (C j) x + C j x * (χ x * rotation j U x))
    Integrable W ∧ (∫ x, W x) = 0 := by
  intro W
  have t := fun j => spin_cancel j c k s u (g j)
  let F := fun j x => χ x * U x * rotation j (C j) x + C j x * (χ x * rotation j U x)
  have i : ∀ j ∈ Finset.univ, Integrable (F j) := fun j _ => (t j).1.add (t j).2.1
  refine ⟨integrable_finsetSum _ i,?_⟩
  unfold W
  erw [integral_finsetSum _ i]
  apply Finset.sum_eq_zero
  intro j _
  unfold F
  rw [integral_add (t j).1 (t j).2.1,(t j).2.2,neg_add_cancel]

theorem point (p : 0 < R) (u : ContDiff ℝ 1 U) (h : ContDiff ℝ 1 H)
    (s : SpinFree H) (x V : Y) (w : 0 ≤ χ x) (v : 0 ≤ ν x) (off : ν x = 0 → ∀ j, C j x = 0)
    (eq : χ x ≠ 0 → J x = (∑ j, rotation j (flux U ν C j) x) -
      fderiv ℝ U x V + Q x) :
    let D := fun y => U y - H y
    let G := flux U ν C
    χ x * (n R (D x) * J x) +
      (χ x * fderiv ℝ (phi R ∘ D) x V + phi R (D x) * fderiv ℝ χ x V) -
      (∑ j, (χ x * n R (D x) * rotation j (G j) x + G j x * (χ x * rotation j (n R ∘ D) x))) ≤
      phi R (D x) * fderiv ℝ χ x V +
        χ x * (|Q x - fderiv ℝ H x V| + R * ∑ j, (C j x)^2 / ν x) := by
  intro D G
  by_cases l : χ x = 0
  · simp [l]
  have d : fderiv ℝ (phi R ∘ D) x V =
      n R (D x) * (fderiv ℝ U x V - fderiv ℝ H x V) := by
    have b := (phi_d p (D x)).comp_hasFDerivAt x
      (((u.differentiable one_ne_zero x).hasFDerivAt).sub (h.differentiable one_ne_zero x).hasFDerivAt)
    erw [b.fderiv]
    rfl
  have b := young p v (D x) (fun j => rotation j U x) (fun j => C j x) off
  have a : n R (D x) * (Q x - fderiv ℝ H x V) ≤ |Q x - fderiv ℝ H x V| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (n_bound p _))
  have f (j) : G j x * (χ x * rotation j (n R ∘ D) x) =
      χ x * (curvature R (D x) * rotation j U x * (ν x * rotation j U x + C j x)) := by
    erw [chain p u h s x j]
    unfold G flux D
    ring
  rw [d,eq l,Finset.sum_add_distrib,← Finset.mul_sum]
  simp_rw [f,← Finset.mul_sum]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a b) w]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
