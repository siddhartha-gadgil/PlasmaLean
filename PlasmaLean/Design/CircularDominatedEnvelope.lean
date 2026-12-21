/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDomination

/-! # The maximal dominated potential below prescribed data on a closed set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F H : ℝ × ℝ → ℝ}
variable {S : Set (ℝ × ℝ)}

theorem Dominated.bound (h : Dominated A F) {M : ℝ} (b : ∀ z, ‖A z‖ ≤ M)
    (x y : ℝ × ℝ) : F y - F x ≤ M * ‖y-x‖ :=
  h x y _ fun z _ => ((A z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (b z) (norm_nonneg _))

theorem Dominated.lipschitz (h : Dominated A F) {M : ℝ} (b : ∀ z, ‖A z‖ ≤ M) :
    LipschitzWith (Real.toNNReal M) F := by
  have hm := (norm_nonneg _).trans (b 0)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ hm,abs_le]
  exact ⟨by rw [norm_sub_rev]; linarith [h.bound b x y],h.bound b y x⟩

theorem Dominated.translate (h : Dominated A F) (v : ℝ × ℝ) (c : ℝ)
    (per : ∀ x, A (x+v) = A x) : Dominated A (fun x => F (x+v)-c) := by
  intro x y M hm
  simp only [sub_sub_sub_cancel_right]
  apply h _ _ M
  rw [segment_eq_image']
  rintro _ ⟨s,hs,rfl⟩
  dsimp only
  rw [add_sub_add_right_eq_sub,add_right_comm x v,per]
  exact hm _ (by rw [segment_eq_image']; exact ⟨s,hs,rfl⟩)

def GreatestBelow (A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)) (S : Set (ℝ × ℝ))
    (H F : ℝ × ℝ → ℝ) : Prop :=
  Dominated A F ∧ (∀ q ∈ S, F q ≤ H q) ∧
    ∀ G, Dominated A G → (∀ q ∈ S, G q ≤ H q) → ∀ q, G q ≤ F q

theorem Dominated.greatest (h : Dominated A H) (hs : S.Nonempty)
    {M : ℝ} (b : ∀ z, ‖A z‖ ≤ M) : ∃ F, GreatestBelow A S H F := by
  let V := fun q => {a : ℝ | ∃ G, Dominated A G ∧ (∀ z ∈ S, G z ≤ H z) ∧ G q = a}
  have ne (q) : (V q).Nonempty := ⟨_,H,h,fun _ _ => le_rfl,rfl⟩
  obtain ⟨z,hz⟩ := hs
  have ub (q) : BddAbove (V q) := by
    refine ⟨H z + M * ‖q-z‖,?_⟩
    rintro _ ⟨G,hg,le,rfl⟩
    linarith [hg.bound b z q,le z hz]
  refine ⟨fun q => sSup (V q),?_,?_,?_⟩
  · intro x y c bound
    refine sub_le_iff_le_add.mpr (csSup_le (ne y) ?_)
    rintro _ ⟨G,hg,le,rfl⟩
    have l : G x ≤ sSup (V x) := le_csSup (ub x) ⟨G,hg,le,rfl⟩
    linarith [hg x y c bound]
  · intro q hq
    apply csSup_le (ne _)
    rintro _ ⟨G,_,le,rfl⟩
    exact le q hq
  · exact fun G hg le q => le_csSup (ub q) ⟨G,hg,le,rfl⟩

theorem GreatestBelow.shift (h : GreatestBelow A S H F) (v : ℝ × ℝ) (c : ℝ)
    (pa : ∀ q, A (q+v) = A q) (ps : ∀ q, q+v ∈ S ↔ q ∈ S)
    (ph : ∀ q, H (q+v) = H q + c) (q : ℝ × ℝ) : F (q+v) = F q + c := by
  have fwd := h.2.2 _ (h.1.translate v c pa) (fun x hx => by
    have e := h.2.1 _ ((ps x).mpr hx)
    rw [ph] at e
    exact sub_le_iff_le_add.mpr e) q
  have rev := h.2.2 _ (h.1.translate (-v) (-c) (fun x => by rw [← sub_eq_add_neg]; simpa using (pa (x-v)).symm))
    (fun x hx => by
      have e := h.2.1 (x-v) ((ps (x-v)).mp (by simpa using hx))
      have d := ph (x-v)
      rw [sub_add_cancel] at d
      rw [← sub_eq_add_neg,sub_neg_eq_add,d]
      exact add_le_add_left e _) (q+v)
  simp only [add_neg_cancel_right,sub_neg_eq_add] at rev
  exact le_antisymm (sub_le_iff_le_add.mp fwd) rev

end PlasmaLean.Circular.Construction.Flow
