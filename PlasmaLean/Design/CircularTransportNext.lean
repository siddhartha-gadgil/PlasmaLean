/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportQuadratic

/-! # Control of all three errors for the next step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open JetData

def errorSize (ω : ℂ) (H V : Angles → ℂ) (y : State5) :=
  max ‖energy H y‖ (max ‖winding ω V y‖ ‖winding ω V y / y.2.2.1‖)

theorem Regular.next_error {p : Scale} {b : Sources} {j : Angles → JetData}
    {L r B : ℝ} (h : Regular p b j L) (pr : 0 < r)
    (small : amp p L * size p ≤ r/2)
    {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) {H V : Angles → ℂ}
    (e : H ((j z).X,(j z).P) = (j z).H) (v : V ((j z).X,(j z).P) = (j z).Hp)
    (dH : HasFDerivAt H (gradient (j z).Hx (j z).Hp) ((j z).X,(j z).P))
    (dV : HasFDerivAt V (gradient (j z).Hpx (j z).Hpp) ((j z).X,(j z).P))
    (be : LocalBound (energy H) (j z).base r B)
    (bv : LocalBound (winding (j z).freq V) (j z).base r B)
    (near : ‖(j z).J - 1‖ ≤ 1/4) (radius : r ≤ 1/2) :
    let y := (j z).base + (j z).delta (b.step p.ω z)
    1/2 ≤ ‖y.2.2.1‖ ∧ errorSize (j z).freq H V y ≤ 2 * loss p L r B * p.e^2 / p.σ^24 := by
  obtain ⟨a,c⟩ := h.quadratic pr small hz e v dH dV be bv
  let y := (j z).base + (j z).delta (b.step p.ω z)
  have inc := (h.displacement hz).trans small
  simp only [delta,Prod.norm_def,max_le_iff] at inc
  have shift : ‖y.2.2.1 - (j z).J‖ ≤ 1/4 := by
    simp only [y,Prod.snd_add,Prod.fst_add,base,delta,add_sub_cancel_left]
    linarith [inc.2.2.1]
  have low : 1/2 ≤ ‖y.2.2.1‖ := by
    have tri := norm_sub_le y.2.2.1 (y.2.2.1 - 1)
    rw [sub_sub_cancel,norm_one] at tri
    have step := norm_add_le (y.2.2.1 - (j z).J) ((j z).J - 1)
    rw [sub_add_sub_cancel] at step
    linarith
  have twice : 2 * loss p L r B * p.e^2 / p.σ^24 =
      2 * (loss p L r B * p.e^2 / p.σ^24) := by ring
  have q : ‖winding (j z).freq V y / y.2.2.1‖ ≤
      2 * loss p L r B * p.e^2 / p.σ^24 := by
    rw [twice,norm_div]
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) low).trans ?_
    change ‖winding (j z).freq V y‖ ≤ _ at c
    linarith
  have nn := (norm_nonneg _).trans a
  refine ⟨low,max_le (a.trans ?_) (max_le (c.trans ?_) q)⟩ <;> rw [twice] <;> linarith

end PlasmaLean.Circular.CoilControl.Newton
