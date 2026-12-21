/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricFibre

/-! # Uniform metric bounds on the pressure interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set Real
namespace MetricData

structure Regular (g : MetricData) : Prop where
  ca : Continuous g.a
  cb : Continuous g.b
  cc : Continuous g.c
  ce : Continuous g.e
  pos : ∀ z, 0 < g.c z
  pd : ∀ z, 0 < g.det z
  pe : ∀ z, 0 < g.e z
  per : ∀ z, ∃ y ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π),
    g.c z = g.c y ∧ g.det z = g.det y ∧ g.e z = g.e y

theorem uniform (g : MetricData) (h : g.Regular) :
    ∃ B l L : ℝ, 0 < B ∧ 0 < l ∧ 0 < L ∧ ∀ t ∈ Icc (0:ℝ) 1, g.Bounds t B l L := by
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ne : K.Nonempty := ⟨(0,0),⟨le_rfl,two_pi_pos.le⟩,⟨le_rfl,two_pi_pos.le⟩⟩
  have cd : Continuous g.det := (h.ca.mul h.cc).sub (h.cb.pow 2)
  have upper : Continuous (fun z => g.e z + 2) := h.ce.add continuous_const
  obtain ⟨x,_,mx⟩ := compact.exists_isMaxOn ne (h.cc.mul upper).continuousOn
  obtain ⟨y,_,my⟩ := compact.exists_isMinOn ne (cd.mul h.ce).continuousOn
  obtain ⟨w,_,mw⟩ := compact.exists_isMaxOn ne (cd.mul upper).continuousOn
  have px : 0 < g.c x * (g.e x + 2) := mul_pos (h.pos x) (by linarith [h.pe x])
  refine ⟨√(g.c x * (g.e x + 2)),g.det y * g.e y,g.det w * (g.e w + 2),
    sqrt_pos.mpr px,mul_pos (h.pd y) (h.pe y),mul_pos (h.pd w) (by linarith [h.pe w]),
    fun t ht => ⟨h.ca,h.cb,h.cc,h.ce,h.pos,h.pd,?_,?_,?_⟩⟩
  · intro z
    obtain ⟨a,ha,c,_,e⟩ := h.per z
    rw [Real.sq_sqrt px.le,level,c,e]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2] : g.e a + 2*t ≤ g.e a + 2)
      (h.pos a).le).trans (mx ha)
  · intro z
    obtain ⟨a,ha,_,d,e⟩ := h.per z
    rw [level,d,e]
    exact (my ha).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) ht.1)) (h.pd a).le)
  · intro z
    obtain ⟨a,ha,_,d,e⟩ := h.per z
    rw [level,d,e]
    exact (mul_le_mul_of_nonneg_left (by linarith [ht.2] : g.e a + 2*t ≤ g.e a + 2)
      (h.pd a).le).trans (mw ha)

end MetricData
end PlasmaLean.Circular.CoilControl.Newton
