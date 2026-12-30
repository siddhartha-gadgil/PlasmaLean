/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingBound

/-! # Common estimates for pressure and angular derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {ρ s C : ℝ}

/-- A common first derivative bound in the two angle variables and also
in the pressure parameter. Periods are handled as constant angle maps. -/
structure Jet (F : ℂ → Angles → ℂ) (ρ s C : ℝ) : Prop where
  angular : ∀ t ∈ ball (0:ℂ) ρ, AnalyticOnNhd ℂ (F t) (strip s)
  parameter : ∀ z ∈ strip s, AnalyticOnNhd ℂ (fun t => F t z) (ball 0 ρ)
  value : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip s, ‖F t z‖ ≤ C
  angle : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip s, ‖fderiv ℂ (F t) z‖ ≤ C
  drop : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip s, ‖deriv (fun v => F v z) t‖ ≤ C

def price (ρ s C : ℝ) := max C (max (2*C/(s/2)) (2*C/(ρ/2)))

theorem jet (p : 0 < ρ) (hs : 0 < s) (F : ℂ → Angles → ℂ)
    (a : ∀ t ∈ ball (0:ℂ) ρ, AnalyticOnNhd ℂ (F t) (strip s))
    (b : ∀ z ∈ strip s, AnalyticOnNhd ℂ (fun t => F t z) (ball 0 ρ))
    (v : ∀ t ∈ ball (0:ℂ) ρ, ∀ z ∈ strip s, ‖F t z‖ ≤ C) :
    Jet F (ρ/2) (s/2) (price ρ s C) := by
  have i : ball (0:ℂ) (ρ/2) ⊆ ball 0 ρ := ball_subset_ball (half_le_self p.le)
  have k : strip (s/2) ⊆ strip s := fun _ => smaller (half_le_self hs.le)
  refine ⟨fun t h => (a _ (i h)).mono k,fun z h => (b _ (k h)).mono i,
    fun t h z j => (v _ (i h) _ (k j)).trans (le_max_left _ _),?_,?_⟩
  · intro t h z j
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have sub : ball z (s/2) ⊆ strip s := by
      intro y hy
      rw [mem_ball,dist_eq_norm] at hy
      have e : z ∈ strip (s-s/2) := by rwa [sub_half]
      simpa only [add_sub_cancel] using strip_add e hy.le
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((a _ (i h)).differentiableOn.mono sub)
      _ (half_pos hs)
    intro y hy
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (v _ (i h) _ (sub hy)) (v _ (i h) _ (k j)))
  intro t h z j
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  have j' := PlasmaLean.Circular.Construction.Flow.Cauchy.ball_derivative (half_pos p) (b _ (k j))
    (fun _ ht => v _ ht _ (k j)) (y := t) (by rwa [sub_half])
  simpa only [deriv, norm_one, mul_one] using ContinuousLinearMap.le_of_opNorm_le _ j' 1

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
