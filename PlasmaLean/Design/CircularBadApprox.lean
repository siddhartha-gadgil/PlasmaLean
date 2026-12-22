/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapLarge

/-! # Two-sided rational approximations from accelerated Farey steps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory

private theorem improve {a : ℝ} (ha : Irrational a) {p r : ℤ} {q s : ℕ}
    (hp : 0 < (q:ℝ)*a-p) (hr : 0 < (r:ℝ)-s*a) (pq : 0 < q) :
    ∃ n : ℕ, (1 ≤ n ∨ (q:ℝ)*a-p < (r:ℝ)-s*a) ∧
      0 < ((q+n*s:ℕ):ℝ)*a-((p+n*r:ℤ):ℝ) ∧
      ((q+n*s:ℕ):ℝ)*a-((p+n*r:ℤ):ℝ) < (r:ℝ)-s*a := by
  let n := ⌊((q:ℝ)*a-p)/((r:ℝ)-s*a)⌋₊
  have h : (n:ℝ) ≤ ((q:ℝ)*a-p)/((r:ℝ)-s*a) := Nat.floor_le (div_nonneg hp.le hr.le)
  have k : ((q:ℝ)*a-p)/((r:ℝ)-s*a) < n+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hr] at h
  rw [div_lt_iff₀ hr] at k
  refine ⟨n,?_,?_,?_⟩
  · by_cases hn : n = 0
    · right
      simpa [hn] using k
    exact Or.inl (by omega)
  · have nz : q+n*s ≠ 0 := by omega
    have neq := ha.ne_rat (((p+n*r:ℤ):ℚ)/(q+n*s:ℕ))
    push_cast at neq
    apply lt_of_le_of_ne
    · push_cast
      linarith
    · intro he
      apply neq
      rw [eq_div_iff (by exact_mod_cast nz : (q:ℝ)+n*s ≠ 0)]
      push_cast at he
      linarith
  · push_cast
    linarith

private theorem brackets (N : ℕ) {a : ℝ} (ha : Irrational a) :
    ∃ (p r : ℤ) (q s : ℕ), N < q ∧ 0 < s ∧
      (q:ℤ)*r-p*s = 1 ∧ 0 < (q:ℝ)*a-p ∧ (q:ℝ)*a-p < (r:ℝ)-s*a := by
  induction N generalizing a with
  | zero =>
    let p := ⌊a⌋
    let r := p+1
    have hp : 0 < (1:ℕ)*a-p := by
      simpa using sub_pos.mpr (((ha.ne_int p).symm).lt_of_le (Int.floor_le a))
    have hr : 0 < (r:ℝ)-(1:ℕ)*a := by
      simp [r,p]
    obtain ⟨n,_,lo,hi⟩ := improve ha hp hr (by decide)
    refine ⟨p+n*r,r,1+n*1,1,by omega,by decide,?_,lo,hi⟩
    push_cast
    unfold r
    ring
  | succ N ih =>
    obtain ⟨p,r,q,s,hn,ps,det,hp,ord⟩ := ih ha.neg
    have hl : 0 < (s:ℝ)*a-((-r:ℤ):ℝ) := by push_cast; linarith
    have hr : 0 < ((-p:ℤ):ℝ)-q*a := by push_cast; linarith
    obtain ⟨n,hn',lo,hi⟩ := improve ha hl hr ps
    have one : 1 ≤ n := hn'.resolve_right (by push_cast; linarith)
    refine ⟨-r+n*(-p),-p,s+n*q,q,?_,by omega,?_,lo,hi⟩
    · have := Nat.le_mul_of_pos_left q one
      omega
    · push_cast
      linarith

theorem approx_below {a : ℝ} (ha : Irrational a) (N : ℕ) :
    ∃ (p : ℤ) (q : ℕ), N < q ∧ IsCoprime p (q:ℤ) ∧
      a-1/(q:ℝ)^2 ≤ (p:ℝ)/q ∧ (p:ℝ)/q < a := by
  obtain ⟨p,r,q,s,hn,ps,det,hp,ord⟩ := brackets N ha
  have pq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have det' : (q:ℝ)*r-p*s = 1 := by exact_mod_cast det
  refine ⟨p,q,hn,⟨-(s:ℤ),r,by linarith⟩,?_,(div_lt_iff₀ pq).mpr (by linarith)⟩
  have sm := mul_le_mul_of_nonneg_left ord.le pq.le
  have sp := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hp.le
  field_simp
  linarith

theorem approx_above {a : ℝ} (ha : Irrational a) (N : ℕ) :
    ∃ (p : ℤ) (q : ℕ), N < q ∧ IsCoprime p (q:ℤ) ∧
      a < (p:ℝ)/q ∧ (p:ℝ)/q ≤ a+1/(q:ℝ)^2 := by
  obtain ⟨p,q,hn,cp,lo,hi⟩ := approx_below ha.neg N
  refine ⟨-p,q,hn,cp.neg_left,?_,?_⟩ <;> rw [Int.cast_neg,neg_div] <;> linarith

end PlasmaLean.Circular.CoilControl
