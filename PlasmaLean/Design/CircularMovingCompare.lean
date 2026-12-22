/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCompact

/-! # Uniform control of the three pressure coefficients on compact sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open PlasmaLean.Circular.Construction.Flow Persist

variable {t m M β x y s : ℝ} {S T : MetricSheet t m M β}

structure MarkedStrip (S : MetricSheet t m M β) (x s : ℝ) : Prop where
  marked : ∃ (K B : Map3) (h : MarkedSeed K B x β), S.g = induced K B ∧ S.F = h.F
  reg : ∀ z ∈ strip s, S.f.Good 0 z (z.1,S.P z) ∧ S.f.Good t z (z.1,S.P z) ∧
      DifferentiableAt ℂ S.P z ∧ DifferentiableAt ℂ S.Q z

theorem MarkedStrip.straight (h : S.MarkedStrip x s) :
    ∀ z ∈ strip s, S.StraightAt x z := by
  obtain ⟨_,_,a,eq,pot⟩ := h.marked
  exact S.marked_strip a eq pot h.reg

theorem compact_comparison {U : Set Packet} (c : IsCompact U) (ok : ∀ p ∈ U, Packet.valid p)
    {L : ℝ} (pl : 1 ≤ L) :
    ∃ A : ℝ, 0 < A ∧ ∀ {t m M β x y D Q : ℝ} {S T : MetricSheet t m M β} {q : Plan},
      q.ρ = 4 → y < x → 0 < D → D ≤ 1 → |t| ≤ D^2 →
      S.MarkedStrip y q.s → T.MarkedStrip x q.s →
      Continuous (fun p : ℝ × ℝ => S.twistCoef (p.1,p.2)) →
      mean S.twistCoef = (Q:ℂ) →
      (∀ v ∈ strip q.s, S.packet v ∈ U ∧ T.packet v ∈ U ∧
        ‖T.packet v - S.packet v‖ ≤ (x-y)*L) →
      S.Comparison T q x y D A A A Q := by
  obtain ⟨C,pc,bd,lip⟩ := Packet.bounds c ok
  refine ⟨C*L,mul_pos pc (zero_lt_one.trans_le pl),?_⟩
  intro t m M β x y D Q S T q rad lt pd unit drop left right cont avg data
  have all (v) (hv : v ∈ strip q.s) := by
    obtain ⟨a,b,h⟩ := data v hv
    have low := (bd _ a).trans (le_mul_of_one_le_right pc.le pl)
    have high := (lip _ b _ a).trans (mul_le_mul_of_nonneg_left h pc.le)
    rw [show C*((x-y)*L) = (x-y)*(C*L) by ring] at high
    simp only [packet_values,Prod.mk_sub_mk,Prod.norm_def,max_le_iff] at low high
    exact And.intro low high
  exact ⟨rad,lt,pd,unit,drop,left.straight,right.straight,cont,avg,
    fun v hv => ⟨(all v hv).1.1,(all v hv).2.1⟩,
    fun v hv => ⟨(all v hv).1.2.1,(all v hv).2.2.1⟩,
    fun v hv => (all v hv).2.2.2⟩

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
