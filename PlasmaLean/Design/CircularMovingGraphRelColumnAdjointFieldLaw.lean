/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldBound

/-! # Adjoint estimate for an actual planar electric and magnetic solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

open Flight Flight.Species Kernel.Local.Reaction

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

/-- The full weak transport operator including the angular generator of the
chosen species, evaluated on a spacetime and momentum probe. -/
def applied (i : Fin 6) (f : (ℝ × ℝ) × Space → ℝ) (x : ℝ × ℝ) (p : Space) :=
  fderiv ℝ f (x,p) ((1,Kinetic.velocity (i,p) 2),chargeForce r i x p) +
    angle i ‖p‖ * AngleTest.lap (fun q => f (x,q)) p

/-- The constant and angular cutoff precede all three quantifiers over
the strip width η, the regularization ε, and the momentum p. -/
theorem actual_adjoint (i : Fin 6) {α : ℝ} (pos : 0 < α)
    (law : ∀ s, 0 < s → angle i s = α/s^3) (R : ℝ) :
    ∃ B : ℝ, R ≤ B ∧ ∃ a : Corrector α B,
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ F : ℝ × ℝ → Space, ContDiff ℝ ∞ F ∧
        ∀ᵐ x ∂Planar.slab T, ‖F x‖ ≤ B ∧
          ‖chargeE r i x - F x‖ ≤ B * (η + strip η x) ∧
          ∀ ε : ℝ, η ≤ ε → ∀ p : Space, 0 < ‖p‖ → ‖p‖ ≤ R →
            |applied r i (a.weighted ε beta F) x p| ≤
              beta x.2 * w ε ‖p‖ * (2*(a.bound + 2) * (1 + strip η x / η)) := by
  obtain ⟨C,c,j⟩ := actual_smoothing r i
  let B := max 1 (max R C)
  have rb : R ≤ B := le_max_of_le_right (le_max_left _ _)
  have cb : C ≤ B := le_max_of_le_right (le_max_right _ _)
  obtain ⟨a⟩ := Corrector.exists_cut pos (show 1 ≤ B from le_max_left _ _)
  refine ⟨B,rb,a,fun η h l => ?_⟩
  obtain ⟨F,cf,hf⟩ := j η h l
  refine ⟨F,cf,?_⟩
  filter_upwards [hf] with x hx
  have n := strip_nonneg η x
  have b := hx.2.1.trans cb
  have err := hx.1.trans (mul_le_mul_of_nonneg_right cb
    (show 0 ≤ η + strip η x by positivity))
  refine ⟨b,err,fun ε pe p u v => ?_⟩
  let V := Kinetic.velocity (i,p) 2
  have d : ‖fderiv ℝ F x (1,V)‖ ≤ B * (1 + (η + strip η x)/η) := by
    refine (hx.2.2.2 V (normal_speed i p)).trans ?_
    exact mul_le_mul cb (by gcongr; linarith) (by positivity) (c.trans cb)
  have t : |⟪p,chargeForce r i x p⟫ - ⟪p,F x⟫| ≤ ‖p‖ * (B * (η + strip η x)) := by
    rw [radial_force,← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left err (norm_nonneg _))
  have z := a.law beta_smooth cf (beta_slope x.2) (normal_speed i p) b u (v.trans rb)
    h pe (add_nonneg h.le n) ((hx.2.2.1 p).trans cb) d t
  rw [applied,law _ u]
  refine z.trans ?_
  have bp := beta_pos x.2
  have wp : 0 ≤ w ε ‖p‖ := Compensated.wp _ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg bp.le wp)
  rw [add_div,div_self h.ne']
  linarith only [mul_nonneg (add_nonneg a.bound_pos.le (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg n h.le)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
