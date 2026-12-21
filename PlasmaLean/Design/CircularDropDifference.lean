/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDropSecant

/-! # A finite difference estimate with arbitrary derivative order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

theorem finite_difference (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ → ℝ) (x r A M : ℝ), 0 < r → 0 ≤ A →
    (∀ j ≤ n, ∀ t ∈ Icc x (x+n*r), HasDerivAt (f j) (f (j+1) t) t) →
    (∀ t ∈ Icc x (x+n*r), |f 0 t| ≤ A) →
    (∀ t ∈ Icc x (x+n*r), |f (n+1) t| ≤ M) →
    |f 1 x| ≤ C*A/r + M*r^n := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro f x r A M hr ha _ _ top
    simpa using (top x (by simp)).trans (le_add_of_nonneg_left (div_nonneg ha hr.le))
  | succ n ih =>
    obtain ⟨C,hc,step⟩ := ih
    refine ⟨2+2*C,by positivity,?_⟩
    intro f x r A M hr ha der low top
    have ext : x + ((n+1:ℕ):ℝ)*r = x+n*r+r := by push_cast; ring
    rw [ext] at der low top
    have sub : Icc x (x+r) ⊆ Icc x (x+n*r+r) :=
      Icc_subset_Icc le_rfl (by linarith [show 0 ≤ (n:ℝ)*r by positivity])
    have sec := secant_step hr (fun t ht => der 0 (by omega) t (sub ht))
      (fun t ht => low t (sub ht)) (B := C*(2*A)/r + (M*r)*r^n)
    have eq : (2+2*C)*A/r + M*r^(n+1) = 2*A/r + (C*(2*A)/r + (M*r)*r^n) := by ring
    rw [eq]
    apply sec
    intro y hy
    let g := fun (j : ℕ) (t : ℝ) => f j (t+(y-x)) - f j t
    change |f 1 y - f 1 x| ≤ _
    rw [← show g 1 x = f 1 y - f 1 x by simp [g] ]
    have inc (t) (ht : t ∈ Icc x (x+n*r)) : Icc t (t+r) ⊆ Icc x (x+n*r+r) :=
      Icc_subset_Icc ht.1 (by linarith [ht.2])
    have shift (t : ℝ) : t+(y-x) ∈ Icc t (t+r) := by
      constructor <;> linarith [hy.1,hy.2]
    apply step g x r (2*A) (M*r) hr (by positivity)
    · intro j hj t ht
      have h := (der j (by omega) _ (inc t ht (shift t))).comp t
        ((hasDerivAt_id' t).add_const (y-x))
      simpa [g,Function.comp_def,Pi.sub_def] using! h.sub (der j (by omega) t
        (inc t ht (left_mem_Icc.mpr (by linarith))))
    · intro t ht
      unfold g
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (low _ (inc t ht (shift t)))
        (low t (inc t ht (left_mem_Icc.mpr (by linarith)))))
    · intro t ht
      exact variation_step hr (fun z hz => der (n+1) le_rfl z (inc t ht hz))
        (fun z hz => top z (inc t ht hz)) _ (shift t)

end PlasmaLean.Circular.CoilControl
