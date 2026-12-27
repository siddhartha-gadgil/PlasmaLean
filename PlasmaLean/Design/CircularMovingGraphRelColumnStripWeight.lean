/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripWidth

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {η ε L R : ℝ}

def tail (L : ℝ) (ρ : Space → ℝ) (p : Space) := (L+1)*ρ p + ρ p / ‖p‖

structure Weight (η R L M : ℝ) (ρ : Space → ℝ) : Prop where
  meas : Measurable ρ
  pos : ∀ p, 0 ≤ ρ p
  move : ∀ p q, ‖q-p‖ ≤ η → ρ p ≤ 3*ρ q
  finite : IntegrableOn (tail L ρ) (ball 0 R)
  estimate : (∫ p in ball 0 R, tail L ρ p) ≤ M

def flat (L R : ℝ) :=
  (L+1) * volume.real (ball (0:Space) R) + surface * (R^2/2)

def singular (L R : ℝ) :=
  (L+1) * (surface * R) + surface * (1 + log (1+R^2)/2)

theorem flat_pos (l : 0 ≤ L) (R : ℝ) : 0 ≤ flat L R := by
  have := surface_nonneg
  unfold flat
  positivity

theorem singular_pos (l : 0 ≤ L) (a : 0 ≤ R) : 0 ≤ singular L R := by
  have := surface_nonneg
  have j := log_nonneg (show 1 ≤ 1+R^2 by linarith [sq_nonneg R])
  unfold singular
  positivity

theorem weight_unit (η L : ℝ) (a : 0 ≤ R) : Weight η R L (flat L R) (fun _ => 1) := by
  have j : IntegrableOn (fun _ : Space => L+1) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨measurable_const,fun _ => zero_le_one,fun _ _ _ => by norm_num,?_,?_⟩
  · unfold tail
    simp only [mul_one]
    exact j.add (floor_integrable R)
  simp only [tail,mul_one,flat]
  rw [integral_add j (floor_integrable R),setIntegral_const,smul_eq_mul,
    Change.floor_mass a,mul_comm (volume.real _)]

theorem weight_inverse (e : 0 < ε) (a : ε ≤ 1) (l : 0 ≤ L) (r : 0 ≤ R)
    (p : η ≤ ε) : Weight η R L (singular L R * (1+log (1/ε))) (fun x => w ε ‖x‖) := by
  have j := (weight_integrable e R).const_mul (L+1)
  have u := cost_integrable e R
  refine ⟨((weight_continuous e).comp continuous_norm).measurable,fun _ => Compensated.wp _ _,
    fun x y h => weight_shift e ((abs_norm_sub_norm_le _ _).trans
      ((norm_sub_rev _ _).le.trans (h.trans p))),j.add u,?_⟩
  unfold tail singular
  rw [integral_add j u,integral_const_mul,add_mul _ _ (1+log (1/ε))]
  have g := log_nonneg ((one_le_div e).mpr a)
  have := surface_nonneg
  exact add_le_add ((mul_le_mul_of_nonneg_left (weight_mass e r) (show 0 ≤ L+1 by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (show 1 ≤ 1+log (1/ε) by linarith))) (cost_mass e a r)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
