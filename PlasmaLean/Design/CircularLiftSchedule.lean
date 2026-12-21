/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportNext
public import PlasmaLean.Design.CircularNewtonBudget

/-! # Geometric strip losses and the total Newton displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology

structure Schedule (s σ e A D r : ℝ) where
  width : ℕ → ℝ
  loss : ℕ → ℝ
  budget : Budget
  init : width 0 = s
  initial : budget.e 0 = e
  pos : ∀ n, 0 < loss n
  unit : ∀ n, loss n ≤ 1
  room : ∀ n, 2*loss n < width n
  shrink : ∀ n, width (n+1) = width n - loss n - loss n
  floor : ∀ n, s/2 ≤ width n
  next : ∀ n, A*(budget.e n)^2/(loss n)^24 ≤ budget.e (n+1)
  cost : ∀ n, D*budget.e n/(loss n)^12 ≤ budget.cost n
  total : (∑' n, budget.cost n) ≤ r/2

/-- Each step uses two strips of width σ/2ⁿ. The same geometric envelope
controls the quadratic recurrence and the smaller loss in the corrections. -/
theorem schedule_exists {s σ A D r : ℝ} (ps : 0 < σ) (hu : σ ≤ 1)
    (room : 8*σ < s) (pa : 0 < A) (pd : 0 < D) (pr : 0 < r) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, Nonempty (Schedule s σ e A D r) := by
  let a := A/σ^24
  let d := D/σ^12
  let b := (2:ℝ)^24
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have tiny (x y : ℝ) (hy : 0 < y) : ∀ᶠ e : ℝ in 𝓝[>] 0, x*e < y :=
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show x * (0 : ℝ) < y by simpa using hy))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,tiny (a*b) (1/2) (by norm_num),
    tiny (2*d) (1/2) (by norm_num),tiny (2*d) (r/2) (half_pos pr)] with e he hab hde hdr
  have pe : 0 < e := he
  let E : ℕ → ℝ := Nat.rec e (fun n x => a * b^n * x^2)
  have nn (n : ℕ) : 0 ≤ E n := by
    cases n with
    | zero => exact pe.le
    | succ n =>
      change 0 ≤ a * b^n * (E n)^2
      positivity
  let q : Budget := ⟨a,b,d,E,ha,hb,hd.le,nn,fun _ => le_rfl,hab.le,hde.le⟩
  let w := fun n : ℕ => σ / 2^n
  have pos (n : ℕ) : 0 < w n := by unfold w; positivity
  refine ⟨⟨fun n => s - 4*σ + 4*w n,w,q,?_,rfl,pos,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp [w]
  · intro n
    exact div_le_one_of_le₀ (hu.trans (one_le_pow₀ (by norm_num))) (by positivity)
  · intro n
    linarith [pos n]
  · intro n
    unfold w
    rw [pow_succ]
    ring
  · intro n
    linarith [pos n]
  · intro n
    change A*(E n)^2/(σ / 2^n)^24 ≤ A/σ^24 * ((2:ℝ)^24)^n * (E n)^2
    rw [div_pow, ← pow_mul, Nat.mul_comm n 24, pow_mul]
    exact le_of_eq (by field_simp)
  · intro n
    change D*E n/(σ / 2^n)^12 ≤ D/σ^12 * (((2:ℝ)^24)^n * E n)
    rw [div_pow, ← pow_mul, Nat.mul_comm n 12, pow_mul]
    calc
      _ = D/σ^12 * (((2:ℝ)^12)^n * E n) := by field_simp
      _ ≤ _ := by
        have := nn n
        gcongr <;> norm_num
  · have h := (newton_decay q.ha q.hb q.hn q.step q.small).2.2
    unfold Budget.cost
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h q.hd).trans ?_
    change d * (2*e) ≤ r/2
    linarith

end PlasmaLean.Circular.CoilControl.Newton
