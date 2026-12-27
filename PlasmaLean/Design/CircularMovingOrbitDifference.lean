/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialDifference

/-! # Half-order orbit estimates for parameter-dependent equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open scoped fwdDiff

variable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The weighted square condition on a sequence of dyadic increments. -/
def SquareSteps (n : ℕ) (x : ℕ → E) : Prop :=
  Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * ‖x j‖^2)

def dyStep (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹

theorem SquareSteps.add {x y : ℕ → E} (a : SquareSteps n x) (b : SquareSteps n y) :
    SquareSteps n (fun j => x j + y j) := by
  unfold SquareSteps at *
  apply ((a.add b).mul_left (2:ℝ)).of_nonneg_of_le (fun j => by positivity)
  intro j
  rw [← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x j) (y j)) 2,
    sq_nonneg (‖x j‖-‖y j‖)]

theorem SquareSteps.sub {x y : ℕ → E} (a : SquareSteps n x) (b : SquareSteps n y) :
    SquareSteps n (fun j => x j - y j) := by
  have c : SquareSteps n (fun j => -y j) := by simpa [SquareSteps] using b
  simpa only [sub_eq_add_neg] using a.add c

/-- Full integer decay is summable at the adjacent half-integer endpoint. -/
theorem SquareSteps.of_power {x : ℕ → E} {C : ℝ}
    (h : ∀ j, ‖x j‖ ≤ C * dyStep j ^ (n+1)) : SquareSteps n x := by
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply (geo.mul_left (C^2)).of_nonneg_of_le (fun j => by positivity)
  intro j
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
    (by positivity : 0 ≤ ((2:ℝ)^j)^(2*n+1))).trans_eq ?_
  rw [dyStep,one_div,inv_pow,inv_pow,mul_pow,inv_pow,← pow_mul ((2:ℝ)^j) (n+1),show (n+1)*2=2*n+1+1 by omega,
    pow_succ _ (2*n+1)]
  field_simp

variable [NormedSpace ℝ E]

private theorem steps_product (m : ℕ) (A : ℕ → ℝ → E →L[ℝ] F) (v : ℕ → ℝ → E)
    (p : ∀ a b : ℕ, a+b=m → SquareSteps n (fun j =>
      (Δ_[dyStep j] ^[a] (A j) 0) (Δ_[dyStep j] ^[b] (v j) (a • dyStep j)))) :
    SquareSteps n (fun j => Δ_[dyStep j] ^[m] (fun t => A j t (v j t)) 0) := by
  induction m generalizing A v with
  | zero => simpa using p 0 0 rfl
  | succ m ih =>
    have x := ih A (fun j => Δ_[dyStep j] (v j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply] using p a (b+1) (by omega))
    have y := ih (fun j => Δ_[dyStep j] (A j)) (fun j t => v j (t+dyStep j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply,fwdDiff_iter_comp_add,add_smul,one_smul]
        using p (a+1) b (by omega))
    have eq (j) : Δ_[dyStep j] (fun t => A j t (v j t)) =
        (fun t => A j t (Δ_[dyStep j] (v j) t)) +
        (fun t => (Δ_[dyStep j] (A j) t) (v j (t+dyStep j))) := by
      funext t
      simp only [fwdDiff,Pi.add_apply,map_sub,sub_apply]
      abel
    simp only [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply]
    exact x.add y


private theorem diff_fixed (h : ℝ) (m : ℕ) (A : E →L[ℝ] F) (v : ℝ → E) (t : ℝ) :
    Δ_[h] ^[m] (fun y => A (v y)) t = A (Δ_[h] ^[m] v t) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,map_sub]

private theorem diff_sub {G : Type*} [AddCommGroup G]
    (h : ℝ) (m : ℕ) (v w : ℝ → G) (t : ℝ) :
    Δ_[h] ^[m] (fun y => v y - w y) t = Δ_[h] ^[m] v t - Δ_[h] ^[m] w t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply',fwdDiff,ih]
    abel

/-- In a translated weak equation, the coefficient at the base point
controls the top difference of the solution. Every remaining product
differentiates the coefficient at least once. -/
theorem half_orbit_solve (A : ℝ → E →L[ℝ] F) (v : ℝ → E)
    {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖A 0 x‖)
    (load : HalfOrbit n (fun t => A t (v t)))
    (terms : ∀ a b : ℕ, 0 < a → a+b=n+1 → SquareSteps n (fun j =>
      (Δ_[dyStep j] ^[a] A 0) (Δ_[dyStep j] ^[b] v (a • dyStep j)))) :
    HalfOrbit n v := by
  have small := steps_product (n := n) (n+1) (fun _ t => A t - A 0) (fun _ => v) (by
    intro a b h
    cases a with
    | zero => simp [SquareSteps]
    | succ a =>
      have c (j) : Δ_[dyStep j] (fun t => A t - A 0) = Δ_[dyStep j] A := by
        funext t
        simp [fwdDiff]
      simpa only [Function.iterate_succ_apply,c] using terms (a+1) b (Nat.succ_pos _) h)
  have e : SquareSteps n (fun j => A 0 (Δ_[dyStep j] ^[n+1] v 0)) := by
    have p : SquareSteps n (fun j => Δ_[dyStep j] ^[n+1] (fun t => A t (v t)) 0) := load
    simpa only [sub_apply,diff_sub,diff_fixed,sub_sub_cancel] using p.sub small
  unfold SquareSteps at e
  apply (e.mul_left (K^2)).of_nonneg_of_le (fun j => by positivity)
  intro j
  rw [mul_left_comm (K^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (inverse _) 2)
    (by positivity)

/-- It suffices to control the top coefficient term by a square function
and to bound mixed differences by their integer powers. -/
theorem half_orbit_of_mixed (A : ℝ → E →L[ℝ] F) (v : ℝ → E)
    {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖A 0 x‖)
    (load : HalfOrbit n (fun t => A t (v t)))
    (top : SquareSteps n (fun j => (Δ_[dyStep j] ^[n+1] A 0) (v ((n+1) • dyStep j))))
    (mixed : ∀ a b : ℕ, 0 < a → 0 < b → a+b=n+1 → ∃ C : ℝ, ∀ j,
      ‖(Δ_[dyStep j] ^[a] A 0) (Δ_[dyStep j] ^[b] v (a • dyStep j))‖ ≤
      C * dyStep j ^ (n+1)) : HalfOrbit n v := by
  apply half_orbit_solve A v inverse load
  intro a b ha h
  by_cases hb : b = 0
  · subst b
    rw [add_zero] at h
    subst a
    exact top
  obtain ⟨C,bound⟩ := mixed a b ha (Nat.pos_of_ne_zero hb) h
  exact SquareSteps.of_power bound

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
