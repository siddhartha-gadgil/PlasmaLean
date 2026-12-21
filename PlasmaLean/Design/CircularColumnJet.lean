/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform column bounds with nine reserved derivatives -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real

variable {τ s r δ c ε : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

private theorem root_bound {j i : ℕ} (hk : (1:ℝ) ≤ k) (hij : i ≤ j) :
    (k:ℝ)^(i-9) ≤ ((k:ℝ)^(((j-9 : ℕ):ℝ)/j))^i := by
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hk
  by_cases hi : i ≤ 9
  · rw [Nat.sub_eq_zero_of_le hi, Nat.cast_zero]
    positivity
  have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ hj]
  rw [Nat.cast_sub (by omega : 9 ≤ i), Nat.cast_sub (by omega : 9 ≤ j)]
  push_cast
  nlinarith [show (i:ℝ) ≤ j by exact_mod_cast hij]

private theorem Stage.reserve_bound (st : Stage τ s r δ E k Y c) (hk : (1:ℝ) ≤ k)
    (i : ℕ) (hi : 1 ≤ i) (t : ℝ) :
    ‖iteratedDeriv i (embed r Y) t‖ ≤ 2^i * (k:ℝ)^(i-9) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have cf : ContDiff ℝ (↑(n+1 : ℕ)) (fun x : ℝ => (x,r)) :=
    contDiff_id.prodMk contDiff_const
  have de : deriv (fun x : ℝ => (x,r)) = fun _ => ((1,0) : Plane) := by
    funext x
    exact ((hasDerivAt_id x).prodMk (hasDerivAt_const x r)).deriv
  change ‖iteratedDeriv (n+1) ((fun x : ℝ => (x,r)) + Y) t‖ ≤ _
  rw [iteratedDeriv_add cf.contDiffAt (st.smooth (n+1)).contDiffAt]
  have A : ‖iteratedDeriv (n+1) (fun x : ℝ => (x,r)) t‖ ≤ 1 := by
    rw [iteratedDeriv_succ', de, iteratedDeriv_const]
    split <;> norm_num [Prod.norm_def]
  have B := (st.high (n+1) t).trans (pow_le_pow_right₀ hk (show n+1-12 ≤ n+1-9 by omega))
  refine (norm_add_le _ _).trans ((add_le_add A B).trans ?_)
  have h2 : (2:ℝ) ≤ 2^(n+1) := le_self_pow₀ (by norm_num) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (by positivity))
  linarith [one_le_pow₀ hk (n := n+1-9)]

noncomputable def columnCost : ℝ := (Nat.factorial 267 : ℝ) * 2^267

theorem columnCost_pos : 0 < columnCost := by
  unfold columnCost
  exact mul_pos (by exact_mod_cast Nat.factorial_pos 267) (by positivity)

theorem Stage.column_jet (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (hk : (2:ℝ) ≤ k) (sm : SmallError 300 ε 1 5 E)
    (u : Plane) (hu : ‖u‖ ≤ 1) (L : Plane →L[ℝ] ℝ) (hl : ‖L‖ ≤ 1) :
    Jet 267 9 k (columnCost*ε) (fun t => L (fderiv ℝ E (embed r Y t) u)) := by
  let U := {x : Plane | x.2 ∈ Ioo 1 5}
  have op : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have mem : range (embed r Y) ⊆ U := by
    rintro _ ⟨x,rfl⟩
    have b := (norm_snd_le (Y x)).trans (st.size x)
    rw [Real.norm_eq_abs, abs_le] at b
    have p : 0 ≤ 1/(k:ℝ) := by positivity
    change r+(Y x).2 ∈ Ioo 1 5
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have cg : ContDiffOn ℝ (↑(267:ℕ)) (fderiv ℝ E) U := fun x hx =>
    ((sm.global x (Ioo_subset_Icc_self hx)).1.fderiv_right (by norm_num)).contDiffWithinAt
  let M := L.comp (ContinuousLinearMap.apply ℝ Plane u)
  have hm : ‖M‖ ≤ 1 := by
    refine M.opNorm_le_bound (by norm_num) ?_
    intro V
    change ‖L (V u)‖ ≤ _
    refine (L.le_of_opNorm_le hl _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_one)
    exact (V.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have cf := cg.comp_contDiff (st.embed_smooth 267) (fun x => mem (mem_range_self x))
  refine ⟨M.contDiff.comp cf,?_,?_⟩
  · intro t
    have eq : embed r Y (t+2*π) = ((embed r Y t).1+2*π,(embed r Y t).2) := by
      ext <;> simp [embed,st.period t]
      ring
    simp only [eq,periodic_derivative sm.1]
  intro j hj t
  have hk1 : 1 ≤ (k:ℝ) := by linarith
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hj' : (j : WithTop ℕ∞) ≤ ↑(267 : ℕ) := by exact_mod_cast hj
  refine (M.norm_iteratedFDeriv_comp_left (x := t) cf.contDiffAt hj').trans
    ((mul_le_of_le_one_left (norm_nonneg _) hm).trans ?_)
  let D := 2 * (k:ℝ)^(((j-9 : ℕ):ℝ)/j)
  have f := norm_iteratedFDeriv_comp_le' mem op.uniqueDiffOn cg (st.embed_smooth 267)
    hj' t (C := ε) (D := D)
  refine (f ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i op (mem (mem_range_self t)),norm_iteratedFDeriv_fderiv]
    exact ((sm.global _ (st.action hd hr t)).2 (i+1) (by omega)).le
  · intro i hi hij
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold D
    rw [mul_pow]
    exact (st.reserve_bound hk1 i hi t).trans
      (mul_le_mul_of_nonneg_left (root_bound hk1 hij) (by positivity))
  · have de : D^j = 2^j * (k:ℝ)^(j-9) := by
      by_cases h : j = 0
      · simp [h]
      unfold D
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
        div_mul_cancel₀ _ (by exact_mod_cast h : (j:ℝ) ≠ 0),Real.rpow_natCast]
    have he : 0 ≤ ε := (norm_nonneg _).trans
      ((sm.global _ (st.action hd hr t)).2 0 (by norm_num)).le
    rw [de,← mul_assoc,mul_right_comm _ ε]
    unfold columnCost
    gcongr
    norm_num

end PlasmaLean.Circular.Construction.Flow.CircleEquation
