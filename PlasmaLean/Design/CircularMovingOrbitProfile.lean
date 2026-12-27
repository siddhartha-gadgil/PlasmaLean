/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitUniform

/-! # Product calculus for translated profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {n k l : ℕ} {K : Set Space} {f : ℕ → Space → E} {g : ℕ → Space → F} {u : ℕ → Space → G}


variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {A : Space → ℝ → E} {B : Space → ℝ → F} {q : ℕ}

/-- All dyadic stencils have finite cost through the half-order endpoint. -/
structure DyProfile (q n : ℕ) (K : Set Space) (A : Space → ℝ → E) : Prop where
  cont : ∀ t, Continuous (fun z => A z t)
  reg : ∀ z ∈ K, ContDiffAt ℝ q (Function.uncurry A) (z,0)
  cost : ∀ k ≤ n+1, ∀ a : ℕ, DyCost n k K
    (fun j x => Δ_[dyStep j] ^[k] (A x) (a • dyStep j))

theorem DyProfile.low (hK : IsCompact K) (a : DyProfile q n K A)
    (hk : k ≤ q) (r : ℕ) :
    UniformStep k K (fun j x => Δ_[dyStep j] ^[k] (A x) (r • dyStep j)) :=
  uniform_delta hK a.cont (fun x hx => (a.reg x hx).of_le (by exact_mod_cast hk)) r

theorem DyProfile.smooth (hK : IsCompact K) (ca : ∀ t, Continuous (fun z => A z t))
    (reg : ∀ z ∈ K, ContDiffAt ℝ ((q+n+1:ℕ)) (Function.uncurry A) (z,0)) :
    DyProfile q n K A := by
  refine ⟨ca,fun z hz => (reg z hz).of_le (by exact_mod_cast (show q ≤ q+n+1 by omega)),
    fun k hk r => ?_⟩
  exact UniformStep.cost hK (fun j => continuous_delta ca _ _ _)
    (uniform_delta hK ca (fun z hz => (reg z hz).of_le
      (by exact_mod_cast (show k ≤ q+n+1 by omega))) r)

theorem DyProfile.add {B : Space → ℝ → E} (hK : IsCompact K)
    (a : DyProfile q n K A) (b : DyProfile q n K B) :
    DyProfile q n K (fun x t => A x t + B x t) := by
  refine ⟨fun t => (a.cont t).add (b.cont t),fun z hz => (a.reg z hz).add (b.reg z hz),
    fun k hk r => ?_⟩
  have eq (x : Space) : (fun t => A x t + B x t) = A x + B x := rfl
  simp only [eq,fwdDiff_iter_add,Pi.add_apply]
  exact (a.cost _ hk r).add hK (b.cost _ hk r)

theorem DyProfile.linear (hK : IsCompact K) (M : E →L[ℝ] F)
    (a : DyProfile q n K A) : DyProfile q n K (fun x t => M (A x t)) := by
  refine ⟨fun t => M.continuous.comp (a.cont t),
    fun z hz => M.contDiff.contDiffAt.comp _ (a.reg z hz),fun k hk r => ?_⟩
  have eq (x : Space) (h t : ℝ) : Δ_[h] ^[k] (fun z => M (A x z)) t =
      M (Δ_[h] ^[k] (A x) t) := by
    clear hk
    induction k generalizing t with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,map_sub]
  simp_rw [eq]
  exact (a.cost _ hk r).of_le hK (fun j => M.continuous.comp ((a.cost _ hk r).cont j))
    (fun _ _ _ => M.le_opNorm _)

theorem DyProfile.bilinear (hK : IsCompact K) (p : n ≤ 2*q)
    (M : E →L[ℝ] F →L[ℝ] G) (a : DyProfile q n K A) (b : DyProfile q n K B) :
    DyProfile q n K (fun x t => M (A x t) (B x t)) := by
  refine ⟨fun t => (M.continuous.comp (a.cont t)).clm_apply (b.cont t),
    fun z hz => (M.contDiff.contDiffAt.comp _ (a.reg z hz)).clm_apply (b.reg z hz),
    fun k hk r => ?_⟩
  have H := DyCost.product (n := n) (k := k) hK k M
    (fun j x t => A x (t+r • dyStep j)) (fun j x t => B x (t+r • dyStep j))
  simp only [fwdDiff_iter_comp_add,zero_add,← add_smul] at H
  have eq (x : Space) (z h : ℝ) :
      Δ_[h] ^[k] (fun t => M (A x (t+z)) (B x (t+z))) 0 =
      Δ_[h] ^[k] (fun t => M (A x t) (B x t)) z := by
    rw [fwdDiff_iter_comp_add (f := fun t => M (A x t) (B x t)),zero_add]
  simp_rw [eq] at H
  apply H
  intro i l e
  subst k
  apply DyCost.bilinear hK M (a.cost i (by omega) r) (b.cost l (by omega) (i+r))
  by_cases small : i ≤ q
  · exact .inl (a.low hK small r)
  · exact .inr (b.low hK (by omega) _)

omit [NormedSpace ℝ E] in
private theorem delta_sub_const (v : ℝ → E) (h t : ℝ) (z : E) (k : ℕ) :
    Δ_[h] ^[k+1] (fun u => v u - z) t = Δ_[h] ^[k+1] v t := by
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply (x := v)]
  have e : Δ_[h] (fun u => v u - z) = Δ_[h] v := by funext u; simp [fwdDiff]
  rw [e]

omit [NormedSpace ℝ E] in
private theorem delta_const_sub (v : ℝ → E) (h t : ℝ) (z : E) (k : ℕ) :
    Δ_[h] ^[k+1] (fun u => z - v u) t = -Δ_[h] ^[k+1] v t := by
  induction k generalizing t with
  | zero => simp [fwdDiff]
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (x := v)]
    simp only [fwdDiff,ih]
    abel

private theorem delta_linear (M : E →L[ℝ] F) (v : ℝ → E) (h t : ℝ) (k : ℕ) :
    Δ_[h] ^[k] (fun u => M (v u)) t = M (Δ_[h] ^[k] v t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,map_sub]

/-- A uniformly invertible equation with constant right side inherits the profile
of its operator. The proof isolates the all-high difference on the unknown. -/
theorem DyProfile.solve (hK : IsCompact K) (p : n ≤ 2*q)
    (M : E →L[ℝ] F →L[ℝ] G) (a : DyProfile q n K A)
    (cb : ∀ t, Continuous (fun z => B z t))
    (rb : ∀ z ∈ K, ContDiffAt ℝ q (Function.uncurry B) (z,0))
    (eq : ∀ x t, M (A x t) (B x t) = M (A x 0) (B x 0))
    (lb : ∀ r : ℕ, ∃ C : ℝ, ∀ j, ∀ x ∈ K, ∀ w : F, ‖w‖ ≤ C * ‖M (A x (r • dyStep j)) w‖) :
    DyProfile q n K B := by
  refine ⟨cb,rb,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk r
    cases k with
    | zero =>
      exact UniformStep.cost hK (fun j => continuous_delta cb _ _ _)
        (uniform_delta hK cb (fun x hx => (rb x hx).of_le (by simp)) r)
    | succ k =>
      let z j := r • dyStep j
      have H := DyCost.product (n := n) (k := k+1) hK (k+1) M
        (fun j x t => A x (t+z j) - A x (z j)) (fun j x t => B x (t+z j))
      have hs : DyCost n (k+1) K (fun j x => Δ_[dyStep j] ^[k+1] (fun t =>
          M (A x (t+z j) - A x (z j)) (B x (t+z j))) 0) := by
        apply H
        intro i l e
        cases i with
        | zero =>
          simp only [Function.iterate_zero_apply,zero_add,sub_self,map_zero,
            zero_apply]
          exact UniformStep.cost hK (fun _ => continuous_const)
            ⟨0,le_rfl,by simp⟩
        | succ i =>
          simp only [delta_sub_const, fwdDiff_iter_comp_add,zero_add,z,← add_smul]
          rw [← e]
          apply DyCost.bilinear hK M (a.cost _ (by omega) r)
            (ih l (by omega) (by omega) (i+1+r))
          by_cases small : i+1 ≤ q
          · exact .inl (a.low hK small r)
          · exact .inr (uniform_delta hK cb
              (fun x hx => (rb x hx).of_le (by exact_mod_cast (show l ≤ q by omega))) _)
      obtain ⟨C,b⟩ := lb r
      apply hs.of_le hK (fun j => continuous_delta cb _ _ _) (C := C)
      intro j x hx
      have e (t : ℝ) : M (A x (t+z j) - A x (z j)) (B x (t+z j)) =
          M (A x 0) (B x 0) - M (A x (z j)) (B x (t+z j)) := by
        rw [map_sub,sub_apply,eq]
      simp only [e,delta_const_sub,norm_neg,delta_linear,fwdDiff_iter_comp_add,zero_add]
      exact b j x hx _
