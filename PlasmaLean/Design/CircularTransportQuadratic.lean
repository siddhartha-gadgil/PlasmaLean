/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportBall
public import PlasmaLean.Design.CircularTransportFamily

/-! # A quadratic Newton step on the narrower angular strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open JetData

def loss (p : Scale) (L r B : ℝ) :=
  3*p.K + 16*B*(amp p L*p.K/r)^2

theorem Regular.quadratic {p : Scale} {b : Sources} {j : Angles → JetData}
    {L r B : ℝ} (h : Regular p b j L) (pr : 0 < r)
    (small : amp p L * size p ≤ r/2)
    {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) {H V : Angles → ℂ}
    (e : H ((j z).X,(j z).P) = (j z).H) (v : V ((j z).X,(j z).P) = (j z).Hp)
    (dH : HasFDerivAt H (gradient (j z).Hx (j z).Hp) ((j z).X,(j z).P))
    (dV : HasFDerivAt V (gradient (j z).Hpx (j z).Hpp) ((j z).X,(j z).P))
    (be : LocalBound (energy H) (j z).base r B)
    (bv : LocalBound (winding (j z).freq V) (j z).base r B) :
    let y := (j z).base + (j z).delta (b.step p.ω z)
    ‖energy H y‖ ≤ loss p L r B * p.e^2 / p.σ^24 ∧
    ‖winding (j z).freq V y‖ ≤ loss p L r B * p.e^2 / p.σ^24 := by
  have nz := h.nz z (smaller (sub_le_self _ p.hs.le) (smaller (sub_le_self _ p.hs.le) hz))
  obtain ⟨de,dv⟩ := (j z).path_derivatives (b.step p.ω z) nz dH dV
  obtain ⟨le,lv⟩ := h.toMatches.linear_bound hz
  rw [← (j z).energy_base nz e] at le
  rw [← (j z).winding_base nz v] at lv
  let δ := amp p L * size p / r
  have inc := h.displacement hz
  have dp : 0 ≤ δ := div_nonneg ((norm_nonneg _).trans inc) pr.le
  have sm : δ ≤ 1/2 := (div_le_iff₀ pr).mpr (by linarith)
  have bound : ‖(j z).delta (b.step p.ω z)‖ ≤ δ*r := by
    rwa [show δ*r = amp p L * size p by unfold δ; field_simp]
  have total : p.residual + 16*B*δ^2 ≤ loss p L r B * p.e^2 / p.σ^24 := by
    have pos := p.hs
    have ck : 0 < p.K := p.C_pos
    have a : p.residual ≤ 3*p.K*p.e^2/p.σ^24 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one pos.le p.hu (by norm_num))
    refine (add_le_add_left a _).trans (le_of_eq ?_)
    unfold δ loss size Scale.K
    field_simp
  exact ⟨(be.step pr dp sm bound de le).trans total,(bv.step pr dp sm bound dv lv).trans total⟩

end PlasmaLean.Circular.CoilControl.Newton
