/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingComparison

/-! # Fixing the pressure disk before the slope and drop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}
  {s L E x d m M r : ℝ} {t : ℝ} {J : Lift} {A : Angular}
variable {δ D B ρ β : ℝ}

/-- A fixed scaled schedule works for the analytic family. A second
schedule of size proportional to the perturbation gives the collar estimate. -/
theorem radius (p : Prepared a γ u d m M r) (h : Setup.LinearWindow q δ) :
    ∃ b B ρ : ℝ, 0 < b ∧ b ≤ 1 ∧ b*(q.r/2)/2 < (q.s/2)/8 ∧
      0 < B ∧ 1 ≤ B*q.e/2 ∧ 1 < B*δ ∧
      0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ d ∧ ρ ≤ b*δ ∧ ρ ≤ b*q.e/2 ∧
      ∀ x t : ℝ, |x-κ| ≤ ρ → |t| < ρ/2 →
        B*error κ x t ≤ b := by
  have s := positive q
  have g := h.1
  have e := p.pos
  have r := half_pos q.hr
  have v := p.time
  obtain ⟨b,y,l⟩ := exists_between (show 0 < min 1 ((q.s/2)/4/(q.r/2)) by positivity)
  obtain ⟨l,o⟩ := lt_min_iff.mp l
  let B := max (2/q.e) (2/δ)
  have pB : 0 < B := by unfold B; positivity
  have be : 2 ≤ B*q.e := (div_le_iff₀ e).mp (le_max_left _ _)
  have bt : 2 ≤ B*δ := (div_le_iff₀ g).mp (le_max_right _ _)
  obtain ⟨ρ,z,k⟩ := exists_between
    (show 0 < min (min (min 1 d) (b*δ)) (min (b*q.e/2) (b/2/B)) by positivity)
  simp only [lt_min_iff] at k
  refine ⟨b,B,ρ,y,l.le,by linarith [(lt_div_iff₀ r).mp o],pB,by linarith,by linarith,
    z,k.1.1.1.le,k.1.1.2.le,k.1.2.le,k.2.1.le,?_⟩
  intro x t a c
  have f : error κ x t ≤ 2*ρ := by unfold error; linarith
  linarith only [mul_le_mul_of_nonneg_left f pB.le,(lt_div_iff₀ pB).mp k.2.2]

theorem patch_reduce {x : ℝ} (h : x ∈ patch κ (2*γ) ρ) (e : ρ ≤ 1) :
    x ∈ patch κ (2*γ) 1 ∧ |x-κ| ≤ ρ ∧ |x| ≤ |κ|+1 := by
  have m := h.2
  rcases m with ⟨c,f⟩
  have j : |x-κ| ≤ ρ := abs_le.mpr (by constructor <;> linarith)
  exact ⟨⟨h.1,by constructor <;> linarith⟩,j,by linarith [abs_sub_abs_le_abs_sub x κ]⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
