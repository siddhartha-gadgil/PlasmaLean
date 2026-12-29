/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedEnvelope

/-! # Phase control at small local momentum scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

namespace Mixture

variable (a : Mixture)

structure Envelopes (Rₘ C : ℝ) : Prop where
  D : Envelope Rₘ C a.D.packet.f
  T : Envelope Rₘ C a.T.packet.f
  E : Envelope Rₘ C a.E.packet.f

theorem envelopes : ∃ Rₘ C : ℝ, 0 < Rₘ ∧ 0 < C ∧ a.Envelopes Rₘ C := by
  obtain ⟨D,d,r,p,u⟩ := a.D.envelope
  obtain ⟨T,t,_,_,v⟩ := a.T.envelope
  obtain ⟨E,e,_,_,w⟩ := a.E.envelope
  exact ⟨max D (max T E),max d (max t e),lt_max_of_lt_left r,lt_max_of_lt_left p,
    u.mono (le_max_left _ _) (le_max_left _ _),
    v.mono (by grind) (by grind),w.mono (by grind) (by grind)⟩

theorem number_bounds {η : ℝ} (hl : 0 < l) (hp : 0 ≤ P) (b : η ≤ 1/2)
    (z : ∀ x, |⟪S x,x⟫| ≤ η * P * ‖x‖^2) :
    P/(2 * l^2 * (a.moments l).total) ≤ a.number l P S ∧
      a.number l P S ≤ 3*P/(2 * l^2 * (a.moments l).total) := by
  have i := Moments.positive_pressure hp b z
  have j := (abs_le.mp (trace_bound z)).2.trans (mul_le_mul_of_nonneg_right b hp)
  have n := (a.moments l).total_pos
  unfold number Moments.count
  constructor <;> field_simp <;> linarith

theorem phase_bound {η C m : ℝ} (hl : 0 < l) (hp : 0 ≤ P)
    (c : 0 ≤ C) (d : 0 < m) (g : m ≤ (a.moments l).total)
    (b : η ≤ 1/2) (z : ∀ x, |⟪S x,x⟫| ≤ η * P * ‖x‖^2) :
    C * (3 * a.number l P S / 2) / l^3 ≤ (3*C / m) * (P / l^5) := by
  have e := (a.number_bounds hl hp b z).2.trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (mul_le_mul_of_nonneg_left g (by positivity)))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 3))
      zero_le_two) c) (pow_pos hl 3).le).trans
  field_simp
  nlinarith [mul_nonneg c hp]

end Mixture

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
