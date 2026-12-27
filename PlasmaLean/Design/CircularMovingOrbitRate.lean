/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitDifferenceBound

/-! # Integer difference estimates for translated linear equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open scoped fwdDiff


open Filter Topology Metric Set


variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {n m : ℕ}

/-- An integer bound for increments at dyadic steps. -/
def StepRate (n : ℕ) (x : ℕ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j‖ ≤ C * dyStep j ^ n

/-- Difference bound of order n at the origin. -/
def AtOrder (n : ℕ) (v : ℝ → E) : Prop :=
  StepRate n (fun j => Δ_[dyStep j] ^[n] v 0)

theorem StepRate.add {x y : ℕ → E} (a : StepRate n x) (b : StepRate n y) :
    StepRate n (fun j => x j + y j) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨D,d,i⟩ := b
  exact ⟨C+D,add_nonneg c d,fun j => (norm_add_le _ _).trans
    ((add_le_add (h j) (i j)).trans_eq (add_mul _ _ _).symm)⟩

theorem StepRate.sub {x y : ℕ → E} (a : StepRate n x) (b : StepRate n y) :
    StepRate n (fun j => x j - y j) := by
  have c : StepRate n (fun j => -y j) := by simpa [StepRate] using b
  simpa only [sub_eq_add_neg] using a.add c

theorem StepRate.of_le {x : ℕ → E} {y : ℕ → F} (a : StepRate n x) {K : ℝ}
    (h : ∀ j, ‖y j‖ ≤ K * ‖x j‖) : StepRate n y := by
  obtain ⟨C,c,b⟩ := a
  refine ⟨|K| * C,by positivity,fun j => (h j).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (b j) (norm_nonneg _) (abs_nonneg _)

theorem StepRate.mixed {x : ℕ → E} {y : ℕ → F} {z : ℕ → G}
    (a : StepRate n x) (b : StepRate m y) {K : ℝ}
    (h : ∀ j, ‖z j‖ ≤ K * ‖x j‖ * ‖y j‖) : StepRate (n+m) z := by
  obtain ⟨C,c,u⟩ := a
  obtain ⟨D,d,v⟩ := b
  refine ⟨|K| * C*D,by positivity,fun j => (h j).trans ?_⟩
  have p := dyStep_pos j
  refine (mul_le_mul (mul_le_mul (le_abs_self _) (u j) (norm_nonneg _) (abs_nonneg _))
    (v j) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

theorem StepRate.square {x : ℕ → E} (a : StepRate (n+1) x) : SquareSteps n x := by
  obtain ⟨_,_,b⟩ := a
  exact SquareSteps.of_power b

theorem AtOrder.zero (v : ℝ → E) : AtOrder 0 v := by
  exact ⟨‖v 0‖,norm_nonneg _,by simp⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem AtOrder.regular {v : ℝ → E} (c : ContDiffAt ℝ n v 0) : AtOrder n v := by
  simpa [AtOrder,StepRate] using dyadic_difference c 0

theorem StepRate.apply {x : ℕ → E →L[ℝ] F} {y : ℕ → E}
    (a : StepRate n x) (b : StepRate m y) : StepRate (n+m) (fun j => x j (y j)) :=
  a.mixed b (K := 1) (by intro j; rw [one_mul]; exact (x j).le_opNorm _)



private theorem rate_product (m : ℕ) (A : ℕ → ℝ → E →L[ℝ] F) (v : ℕ → ℝ → E)
    (p : ∀ a b : ℕ, a+b=m → StepRate n (fun j =>
      (Δ_[dyStep j] ^[a] (A j) 0) (Δ_[dyStep j] ^[b] (v j) (a • dyStep j)))) :
    StepRate n (fun j => Δ_[dyStep j] ^[m] (fun t => A j t (v j t)) 0) := by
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


/-- Solve at a single order when the mixed terms have already been bounded. -/
theorem AtOrder.solve (A : ℝ → E →L[ℝ] F) (v : ℝ → E)
    {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖A 0 x‖)
    (load : AtOrder n (fun t => A t (v t)))
    (terms : ∀ a b : ℕ, 0 < a → a+b=n → StepRate n (fun j =>
      (Δ_[dyStep j] ^[a] A 0) (Δ_[dyStep j] ^[b] v (a • dyStep j)))) :
    AtOrder n v := by
  have small := rate_product (n := n) n (fun _ t => A t - A 0) (fun _ => v) (by
    intro a b h
    cases a with
    | zero =>
      refine ⟨0,le_rfl,?_⟩
      simp
    | succ a =>
      have c (j) : Δ_[dyStep j] (fun t => A t - A 0) = Δ_[dyStep j] A := by
        funext t
        simp [fwdDiff]
      simpa only [Function.iterate_succ_apply,c] using terms (a+1) b (Nat.succ_pos _) h)
  have e : StepRate n (fun j => A 0 (Δ_[dyStep j] ^[n] v 0)) := by
    unfold AtOrder at load
    simpa only [sub_apply,diff_sub,diff_fixed,sub_sub_cancel] using load.sub small
  exact e.of_le (K := K) fun _ => inverse _

/-- The lower-order energy recurrence. Only positive differences of the
coefficient enter the induction, so the second factor is always known at
a strictly lower order. The mixed hypothesis is about the product itself
and allows a change of norms between low and high coefficient orders. -/
theorem AtOrder.recursion (A : ℝ → E →L[ℝ] F) (v : ℝ → E)
    {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖A 0 x‖)
    (load : ∀ m ≤ n, AtOrder m (fun t => A t (v t)))
    (shift : ∀ a b : ℕ, a+b ≤ n → AtOrder b v →
      StepRate b (fun j => Δ_[dyStep j] ^[b] v (a • dyStep j)))
    (terms : ∀ a b : ℕ, 0 < a → a+b ≤ n →
      StepRate b (fun j => Δ_[dyStep j] ^[b] v (a • dyStep j)) →
      StepRate (a+b) (fun j =>
        (Δ_[dyStep j] ^[a] A 0) (Δ_[dyStep j] ^[b] v (a • dyStep j)))) :
    ∀ m ≤ n, AtOrder m v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro le
    refine AtOrder.solve A v inverse (load m le) ?_
    intro a b ha e
    subst m
    exact terms a b ha le (shift a b le (ih b (by omega) (by omega)))

/-- The recurrence and the fractional endpoint may use different norms
for each product. No estimate on the top operator norm is required. -/
theorem half_orbit_recurrence (A : ℝ → E →L[ℝ] F) (v : ℝ → E)
    {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖A 0 x‖)
    (load : ∀ m ≤ n, AtOrder m (fun t => A t (v t)))
    (endLoad : HalfOrbit n (fun t => A t (v t)))
    (shift : ∀ a b : ℕ, a+b ≤ n+1 → AtOrder b v →
      StepRate b (fun j => Δ_[dyStep j] ^[b] v (a • dyStep j)))
    (terms : ∀ a b : ℕ, 0 < a → a ≤ n → a+b ≤ n+1 →
      StepRate b (fun j => Δ_[dyStep j] ^[b] v (a • dyStep j)) →
      StepRate (a+b) (fun j =>
        (Δ_[dyStep j] ^[a] A 0) (Δ_[dyStep j] ^[b] v (a • dyStep j))))
    (top : SquareSteps n (fun j => (Δ_[dyStep j] ^[n+1] A 0) (v ((n+1) • dyStep j)))) :
    HalfOrbit n v := by
  have lower := AtOrder.recursion A v inverse load
    (fun a b h => shift a b (by omega)) (fun a b ha h => terms a b ha (by omega) (by omega))
  apply half_orbit_solve A v inverse endLoad
  intro a b ha e
  by_cases hb : b = 0
  · subst b
    rw [add_zero] at e
    subst a
    exact top
  have r := terms a b ha (by omega) e.le (shift a b e.le (lower b (by omega)))
  rw [e] at r
  exact r.square

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
