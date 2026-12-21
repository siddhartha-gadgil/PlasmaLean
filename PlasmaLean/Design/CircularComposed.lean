/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStageReduction
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Derivative bounds for the perturbation on a lifted circle -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real

variable {τ s r δ c ε : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem Stage.embed_bound (st : Stage τ s r δ E k Y c) (hk : (2:ℝ) ≤ k)
    (i : ℕ) (hi : 1 ≤ i) (t : ℝ) :
    ‖iteratedDeriv i (embed r Y) t‖ ≤ (k:ℝ)^i := by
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
  have h1 : (1:ℝ) ≤ k := by linarith
  have B := (st.high (n+1) t).trans (pow_le_pow_right₀ h1 (show n+1-12 ≤ n by omega))
  refine (norm_add_le _ _).trans ((add_le_add A B).trans ?_)
  rw [pow_succ]
  nlinarith [one_le_pow₀ h1 (n := n)]

theorem Stage.composed (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (hk : (2:ℝ) ≤ k) (sm : SmallError 300 ε 1 5 E)
    (j : ℕ) (hj : j ≤ 300) (t : ℝ) :
    ‖iteratedDeriv j (E ∘ embed r Y) t‖ ≤ (j.factorial:ℝ)*ε*(k:ℝ)^j := by
  let U := {x : Plane | x.2 ∈ Ioo 1 5}
  have op : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have mem : range (embed r Y) ⊆ U := by
    rintro _ ⟨x,rfl⟩
    have b := (norm_snd_le (Y x)).trans (st.size x)
    rw [Real.norm_eq_abs, abs_le] at b
    have p : 0 ≤ 1/(k:ℝ) := by positivity
    change r+(Y x).2 ∈ Ioo 1 5
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have cg : ContDiffOn ℝ (↑(300:ℕ)) E U :=
    fun x hx => (sm.global x (Ioo_subset_Icc_self hx)).1.contDiffWithinAt
  have cf : ContDiff ℝ (↑(300:ℕ)) (embed r Y) :=
    (contDiff_id.prodMk contDiff_const).add (st.smooth 300)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine norm_iteratedFDeriv_comp_le' mem op.uniqueDiffOn cg cf (by exact_mod_cast hj) t ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i op (mem (mem_range_self t))]
    exact ((sm.global _ (st.action hd hr t)).2 i (hi.trans hj)).le
  · intro i hi _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact st.embed_bound hk i hi t

end PlasmaLean.Circular.Construction.Flow.CircleEquation
