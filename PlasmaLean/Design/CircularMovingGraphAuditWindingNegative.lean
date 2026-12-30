/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingLift

/-! # Positive square-root branch for pressure changes of either sign -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {p : Label} {r R m M : ℝ}

/-- A real discriminant margin at zero persists at small negative as
well as positive drops. Both curvature constants are fixed in advance. -/
theorem signed_domain (h : g.Regular) (pr : 0 < r) :
    ∃ δ m M : ℝ, 0 < δ ∧ 0 < m ∧ 0 < M ∧
      ∀ t : ℝ, |t| < δ → ∃ U : Domain (g.H t) (g.V t) m M,
        U.S = g.safe t (r/2) ∧ g.safe 0 r ⊆ U.S := by
  obtain ⟨B,l,L,hB,hl,hL,all⟩ := g.uniform h
  have a := all 1 ⟨zero_le_one,le_rfl⟩
  have b := all 0 ⟨le_rfl,zero_le_one⟩
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have c : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have n : K.Nonempty := ⟨(0,0),⟨le_rfl,two_pi_pos.le⟩,⟨le_rfl,two_pi_pos.le⟩⟩
  obtain ⟨x,_,e⟩ := c.exists_isMinOn n h.ce.continuousOn
  have px := h.pe x
  refine ⟨min 1 (min (g.e x / 4) (r^2 / (2*B^2))),
    (l/2)/B^3,L/(r/2)^3,by positivity,by positivity,by positivity,?_⟩
  intro t ht
  simp only [lt_min_iff] at ht
  have f (z) : g.level t z ≤ g.level 1 z := by
    unfold MetricData.level
    linarith [(abs_lt.mp ht.1).2]
  have q : g.Bounds t B (l/2) L := by
    refine ⟨h.ca,h.cb,h.cc,h.ce,h.pos,h.pd,fun z =>
      (mul_le_mul_of_nonneg_left (f z) (h.pos z).le).trans (a.max z),?_,fun z =>
      (mul_le_mul_of_nonneg_left (f z) (h.pd z).le).trans (a.high z)⟩
    intro z
    obtain ⟨y,k,_,_,w⟩ := h.per z
    have r : g.level 0 z ≤ 2*g.level t z := by
      unfold MetricData.level
      linarith [w,show g.e x ≤ g.e y from e k,(abs_lt.mp ht.2.1).1]
    linarith [b.low z,mul_le_mul_of_nonneg_left r (h.pd z).le]
  refine ⟨q.domain (half_pos pr) hB (half_pos hl),rfl,?_⟩
  rintro ⟨z,v⟩ j
  have d : 2 * g.c z ≤ B^2 := by
    have p := a.max z
    unfold MetricData.level at p
    nlinarith [mul_pos (h.pos z) (h.pe z)]
  change r^2 ≤ g.disc 0 z v at j
  change (r/2)^2 ≤ g.disc t z v
  unfold MetricData.disc MetricData.level at j ⊢
  nlinarith [(lt_div_iff₀ (by positivity : 0 < 2*B^2)).mp ht.2.2,
    mul_le_mul_of_nonneg_right d (abs_nonneg t),
    mul_le_mul_of_nonneg_left (neg_le_abs t) (h.pos z).le,sq_nonneg r]

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
