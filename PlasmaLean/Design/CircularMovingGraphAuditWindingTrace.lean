/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingFamily

/-! # A single controlled trace represents the analytic pressure differential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {κ γ ρ s C r m M L D : ℝ} {K B : Map3}
    {J : ℝ → Lift} {A : ℝ → ℂ → Angular}
    {a : Surface (induced K B) κ}
    {x t : ℝ}

def physical (J : ℝ → Lift) (A : ℝ → ℂ → Angular) (x t : ℝ) : Label :=
  slice (potential (J x t) (A x t))

theorem trace (z : Family a γ ρ s C r m M L D J A) (seed : ImmersedSeed K B κ)
    (h : x ∈ patch κ (2*γ) ρ) (ht : |t| < ρ/2) (p : 0 < error κ x t) :
    ∃ Y : WindingTrace K B t x r (J x t).b.re,
      fderiv ℝ Y.F = fderiv ℝ (physical J A x t) ∧
      PotentialControl Y.F a.l.W (s/2) L (D*error κ x t) x := by
  obtain ⟨G,w⟩ := (z.branch x h).physical t ht
  obtain ⟨Y,m,c,v,e,b⟩ := (z.deviation x h t ht).2.2 p G w
  obtain ⟨T,j⟩ := seed.realizeWithPotential m c v
  refine ⟨T,?_,?_⟩
  · rw [j,e,w.potential]
    rfl
  · rwa [j]

theorem threshold {η₀ : ℝ} (k : κ ∈ CoilControl.retained η₀ 1)
    (_p : 0 < 2*γ) (b : 2*γ < η₀) : γ ≤ 1 ∧ κ ∈ CoilControl.retained (2*γ) 1 := by
  have q := k 1 one_pos ⌊κ⌋
  simp only [Nat.cast_one,one_pow,div_one,one_mul] at q
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le κ))] at q
  refine ⟨by linarith [Int.lt_floor_add_one κ],?_⟩
  intro j h n
  exact (div_le_div_of_nonneg_right b.le (by positivity)).trans (k j h n)

theorem initial (z : Family a γ ρ s C r m M L D J A)
    (p : 0 < γ) (h : κ ∈ CoilControl.retained (2*γ) 1) :
    J κ 0 = a.l ∧ (∀ z ∈ strip (s/2), A κ 0 z = z.1) ∧
      physical J A κ 0 = slice a.l.W := by
  have k : κ ∈ patch κ (2*γ) ρ :=
    ⟨retained_mono (by positivity) h (by norm_num),by simp [z.disk.le]⟩
  have q := (z.branch κ k).base rfl
  have u := (z.branch κ k).complex _ (mem_ball_self (half_pos z.disk))
  have e (w) (hw : w ∈ strip (s/2)) : A κ 0 w = w.1 := by
    have j := (u.label _ hw).1
    rwa [q,a.id] at j
  refine ⟨q,e,?_⟩
  funext v
  simp only [physical,slice,potential,Complex.ofReal_zero,q,
    e (v.1,v.2) (by simp [strip,half_pos z.width])]

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
