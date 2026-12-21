/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularQuadraticSupport

/-! # Total size of the jumps on a poloidal loop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {B : ℝ}

theorem QuadraticUpper.loop (h : QuadraticUpper F B) (pb : 0 < B)
    (lf : LipschitzWith L F) (fx : ∀ x t, F (x+2*π,t) = F (x,t))
    (a t : ℝ) (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Ico a (a+2*π))
    (U V : ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (pair : ∀ x ∈ s, Reachable F (x,t) (U x) ∧ Reachable F (x,t) (V x)) :
    ∑ x ∈ s, |U x (1,0)-V x (1,0)| ≤ 2*π*B := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|ne
  · rw [Finset.sum_empty]; positivity
  obtain ⟨b,lb,ub⟩ := exists_between
    (show s.max' ne - 2*π < a from sub_lt_iff_lt_add.mpr (hs _ (s.max'_mem ne)).2)
  obtain ⟨J,pj⟩ := reachable_exists lf (b,t)
  have pj' : Reachable F (b+2*π,t) J := by
    simpa [Prod.mk_add_mk] using pj.shift (2*π,0) 0 (by rintro ⟨x,y⟩; simp [Prod.mk_add_mk,fx])
  have step (r : Finset ℝ) (sub : r ⊆ s) (z : ℝ) (bz : b < z) (rz : ∀ x ∈ r, x < z)
      (K : ℝ × ℝ →L[ℝ] ℝ) (pk : Reachable F (z,t) K) :
      ∑ x ∈ r, |U x (1,0)-V x (1,0)| ≤ J (1,0)-K (1,0)+B*(z-b) := by
    induction r using Finset.induction_on_max generalizing z K with
    | empty =>
      rw [Finset.sum_empty]
      linarith [h.slope pb lf pj pk bz]
    | insert x r high ih =>
      have mem := sub (Finset.mem_insert_self x r)
      have bx := ub.trans_le (hs x mem).1
      have xz := rz x (Finset.mem_insert_self x r)
      obtain ⟨u,v⟩ := pair x mem
      have prev := ih (Finset.Subset.trans (Finset.subset_insert x r) sub) x bx high
      rw [Finset.sum_insert (fun hx => lt_irrefl x (high x hx))]
      rcases le_total (V x (1,0)) (U x (1,0)) with le|le
      · rw [abs_of_nonneg (sub_nonneg.mpr le)]
        linarith [prev _ u,h.slope pb lf v pk xz]
      · rw [abs_of_nonpos (sub_nonpos.mpr le)]
        linarith [prev _ v,h.slope pb lf u pk xz]
  have top : ∀ x ∈ s, x < b+2*π :=
    fun x hx => (Finset.le_max' s x hx).trans_lt (sub_lt_iff_lt_add.mp lb)
  linarith [step s (by rfl) _ (by linarith [two_pi_pos] : b < b+2*π) top J pj']

end PlasmaLean.Circular.Construction.Flow
