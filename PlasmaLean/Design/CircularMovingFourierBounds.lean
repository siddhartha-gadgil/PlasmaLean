/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyLoad

/-! # Fourier hypotheses for uniform derivative estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace



variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]


open Frequency

theorem DerivativeBounds.of_fourier
    {A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {T : X →L[ℝ] Y} {P : ℕ → Submodule ℝ X}
    {s : ℕ} (hs : 2 ≤ s) (m : ℕ)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (k : ∀ n, ι n → ℤ × ℤ)
    (mult : ∀ n, Multiplicity m (k n))
    (build : ∀ n, (ι n → ℝ) → X) (coeff : ∀ n, X → ι n → ℝ)
    (mem : ∀ n z, build n z ∈ P n)
    (expansion : ∀ n x, x ∈ P n → build n (coeff n x) = x)
    (inverse : ∀ n z, coeff n (build n z) = z)
    (M : ∀ n, ι n → ι n → ℝ) (symmetric : ∀ n i j, M n i j = M n j i)
    (matrix : ∀ n z v, A (build n z) (build n v) = modePair (M n) z v)
    {C a b c : ℝ} (pc : 0 ≤ C) (pa : 0 ≤ a) (pb : 0 ≤ b) (pl : 0 ≤ c)
    (decay : ∀ n i j, |M n i j| * R (k n i) (k n j) ^ (s+4) ≤
      C * min (R (k n i) 0) (R (k n j) 0))
    (norm : ∀ n z, ‖build n z‖^2 ≤ a * ∑ i, (R (k n i) 0 ^ s * z i)^2)
    (reverse : ∀ n z, (∑ i, (R (k n i) 0 ^ s * z i)^2) ≤ b * ‖build n z‖^2)
    (lower : ∀ n z, (∑ i, (Frequency.weight s (k n i) * z i)^2) ≤ c * ‖T (build n z)‖^2)
    {g : ℝ} (pg : 0 ≤ g)
    (coercive : ∀ n z, (∑ i, R (k n i) 0 * (z i)^2) ≤ g * A (build n z) (build n z))
    (load : ∀ y, ∃ (f : ∀ n, ι n → ℝ) (L : ℝ), 0 ≤ L ∧
      (∀ n z, B (build n z) y = ∑ i, z i * f n i) ∧
      ∀ n, (∑ i, (Frequency.weight s (k n i) * f n i)^2) ≤ L) :
    DerivativeBounds A B T P := by
  obtain ⟨K,pK,error⟩ := fourier_error hs m pc
  let d := fun n => derivative s ∘ k n
  let D := fun n x => build n (d n * coeff n x)
  have twice (n x) : D n (D n x) = build n (d n ^ 2 * coeff n x) := by
    unfold D
    rw [inverse,pow_two,mul_assoc]
  refine ⟨D,a*g,0,K*c,by positivity,le_rfl,by positivity,fun n _ _ => mem n _,?_,?_,?_⟩
  · intro n x hx
    rw [zero_mul,add_zero,mul_assoc]
    have h := norm n (coeff n x)
    rw [expansion n x hx,energy_eq hs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (coercive n (d n * coeff n x)) pa)
  · intro n x hx
    rw [twice]
    unfold D
    have mate : A (build n (d n ^ 2 * coeff n x)) x =
        modePair (M n) (d n ^ 2 * coeff n x) (coeff n x) := by
      rw [← matrix,expansion n x hx]
    rw [matrix,mate,mul_assoc]
    have h := lower n (coeff n x)
    rw [expansion n x hx] at h
    exact (error _ (k n) (mult n) (M n) (symmetric n) (decay n) (coeff n x)).trans
      (mul_le_mul_of_nonneg_left h pK)
  · intro y
    obtain ⟨f,L,pL,data,bd⟩ := load y
    refine ⟨Real.sqrt b * Real.sqrt L,fun n x hx => ?_⟩
    rw [twice,data]
    have h := reverse n (coeff n x)
    rw [expansion n x hx] at h
    have v := (load_bound hs (k n) (coeff n x) (f n)).trans
      (mul_le_mul (Real.sqrt_le_sqrt h) (Real.sqrt_le_sqrt (bd n))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul pb,Real.sqrt_sq (norm_nonneg x),mul_right_comm] at v
    exact (le_abs_self _).trans v

end PlasmaLean.Circular.Construction.Flow.Persist
