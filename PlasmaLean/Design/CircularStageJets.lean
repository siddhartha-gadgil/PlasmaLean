/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularColumnJet
public import PlasmaLean.Design.CircularJetProjection

/-! # Component bounds for the derivative and the scaled residual -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real

variable {τ s r δ c ε : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem Stage.columns (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (hk : (2:ℝ) ≤ k) (sm : SmallError 300 ε 1 5 E)
    (u : Plane) (hu : ‖u‖ ≤ 1) :
    Jet 267 9 k (columnCost*ε) (fun t => (fderiv ℝ E (embed r Y t) u).1) ∧
    Jet 267 9 k (columnCost*ε) (fun t => (fderiv ℝ E (embed r Y t) u).2) := by
  exact ⟨st.column_jet hd hr hk sm u hu (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact norm_fst_le x),
    st.column_jet hd hr hk sm u hu (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact norm_snd_le x)⟩

theorem residual_jets (τ : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {s r δ ε c : ℝ} {E : Plane → Plane} {Y : ℝ → Plane},
      Stage τ s r δ E k Y c → δ ≤ 1/2 → r ∈ Icc 2 4 → s ≠ 0 →
      SmallError 300 ε 1 5 E → ε ≤ 1 →
      let R := rescaledDefect τ s r c E Y
      Jet 6 0 1 (1/(k:ℝ)^53) (fun t => (R t).1) ∧
      Jet 6 0 1 (1/(k:ℝ)^53) (fun t => (R t).2) ∧
      Jet 264 0 k ((k:ℝ)^3) (fun t => (R t).1) ∧
      Jet 264 0 k ((k:ℝ)^3) (fun t => (R t).2) := by
  obtain ⟨K,hK⟩ := residual_bounds τ
  refine ⟨K,?_⟩
  intro k hk s r δ ε c E Y st hd hr hs sm he R
  obtain ⟨high,low,_⟩ := hK k hk st hd hr hs sm he
  obtain ⟨cr,pr⟩ := st.regular hd hr sm
  have aux (L : Plane →L[ℝ] ℝ) (hl : ∀ x, ‖L x‖ ≤ ‖x‖) :
      Jet 6 0 1 (1/(k:ℝ)^53) (L ∘ R) ∧ Jet 264 0 k ((k:ℝ)^3) (L ∘ R) := by
    have cc : ContDiff ℝ 300 (L ∘ R) := L.contDiff.comp cr
    have pp : Function.Periodic (L ∘ R) (2*π) := fun x => congrArg L (pr x)
    have bound (j : ℕ) (hj : j ≤ 300) (t : ℝ) :
        ‖iteratedDeriv j (L ∘ R) t‖ ≤ ‖iteratedDeriv j R t‖ := by
      have cj : ContDiff ℝ j R := cr.of_le (by exact_mod_cast hj)
      rw [iterated_linear L j cj]
      exact hl _
    refine ⟨⟨cc.of_le (by norm_num), pp, ?_⟩, ⟨cc.of_le (by norm_num), pp, ?_⟩⟩
    · intro j hj t
      rw [one_pow,mul_one]
      exact (bound j (by omega) t).trans (low j hj t)
    · intro j hj t
      rw [Nat.sub_zero,← pow_add,add_comm 3 j]
      exact (bound j (by omega) t).trans (high j (by omega) t)
  obtain ⟨a,b⟩ := aux (ContinuousLinearMap.fst ℝ ℝ ℝ) norm_fst_le
  obtain ⟨c,d⟩ := aux (ContinuousLinearMap.snd ℝ ℝ ℝ) norm_snd_le
  exact ⟨a,c,b,d⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
