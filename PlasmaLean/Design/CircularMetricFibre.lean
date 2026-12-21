/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricBranch

/-! # Uniform curvature and convex fibres on a discriminant superlevel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace MetricData

structure Bounds (g : MetricData) (t B l L : ℝ) : Prop where
  ca : Continuous g.a
  cb : Continuous g.b
  cc : Continuous g.c
  ce : Continuous g.e
  pos : ∀ z, 0 < g.c z
  pd : ∀ z, 0 < g.det z
  max : ∀ z, g.c z * g.level t z ≤ B^2
  low : ∀ z, l ≤ g.det z * g.level t z
  high : ∀ z, g.det z * g.level t z ≤ L

variable {g : MetricData} {t B l L r : ℝ} (h : g.Bounds t B l L)

def safe (g : MetricData) (t r : ℝ) : Set Phase := {w | r^2 ≤ g.disc t w.1 w.2}

include h

theorem Bounds.range (hr : 0 < r) (hb : 0 < B) (hl : 0 < l)
    {z : ℝ × ℝ} {p : ℝ} (hp : (z,p) ∈ g.safe t r) :
    l/B^3 ≤ g.Q t z p ∧ g.Q t z p ≤ L/r^3 := by
  change r^2 ≤ g.disc t z p at hp
  have lo : r ≤ g.root t z p := by
    rw [root,← Real.sqrt_sq hr.le]
    exact Real.sqrt_le_sqrt hp
  have hi : g.root t z p ≤ B := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hb.le,(sub_le_self _ (mul_nonneg (h.pd z).le (sq_nonneg p))).trans (h.max z)⟩
  have pr := hr.trans_le lo
  have pos := hl.trans_le (h.low z)
  exact ⟨div_le_div₀ pos.le (h.low z) (by positivity) (pow_le_pow_left₀ pr.le hi _),
    div_le_div₀ (pos.le.trans (h.high z)) (h.high z) (by positivity) (pow_le_pow_left₀ hr.le lo _)⟩

theorem Bounds.segment (z : ℝ × ℝ) (x y : ℝ)
    (hx : (z,x) ∈ g.safe t r) (hy : (z,y) ∈ g.safe t r) (p : ℝ) (hp : p ∈ uIcc x y) :
    (z,p) ∈ g.safe t r := by
  have aux (a b : ℝ) (ha : (z,a) ∈ g.safe t r) (hb : (z,b) ∈ g.safe t r)
      (ap : a ≤ p) (pb : p ≤ b) : (z,p) ∈ g.safe t r := by
    change r^2 ≤ g.disc t z p
    rcases le_total p 0 with neg|pos
    · exact le_trans (show r^2 ≤ g.disc t z a from ha)
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (by nlinarith : p^2 ≤ a^2) (h.pd z).le) _)
    · exact le_trans (show r^2 ≤ g.disc t z b from hb)
        (sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos pb _) (h.pd z).le) _)
  rcases mem_uIcc.mp hp with h|h
  · exact aux x y hx hy h.1 h.2
  · exact aux y x hy hx h.1 h.2

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
