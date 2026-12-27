/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierMajor

/-! # The regular and singular parts of the drift majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

theorem convective {χ g g' k k' b d Φ c J C B F : ℝ}
    (cx : χ ∈ Icc (0:ℝ) 1) (a : 0 ≤ g) (g₀ : g ≤ 2*b) (b₀ : 0 ≤ b)
    (p : 0 ≤ k) (j : 0 ≤ J) (δ : 0 ≤ d) (m : 0 ≤ Φ) (u : Φ ≤ c)
    (o : 0 ≤ C) (f : 0 ≤ F) (l : 0 ≤ B)
    (kh : k ≤ B*J) (fh : |k'| ≤ F*J*(1+d)) (gh : |g'| ≤ b*(C*(1+d))) :
    χ * (g' * k + g * k') * Φ ≤ (C*B+2*F) * (b*c*J + b*c*J*d) := by
  have n := m.trans u
  have e : g' * k ≤ b*(C*(1+d)) * (B*J) :=
    mul_le_mul ((le_abs_self _).trans gh) kh p (by positivity)
  have t : g * k' ≤ (2*b) * (F*J*(1+d)) := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans fh) a).trans ?_
    exact mul_le_mul_of_nonneg_right g₀ (by positivity)
  have s := mul_le_mul_of_nonneg_left (add_le_add e t) cx.1
  exact (mul_le_mul (s.trans (mul_le_of_le_one_left (by positivity) cx.2))
    u m (by positivity)).trans_eq (by ring)

theorem phi_cost {η α : ℝ} {x : Y × Y} (p : 0 < η) (q : η ≤ ‖x.1.2‖)
    (U : ℝ → Y → ℝ) (t : ℝ) :
    phi (depth α η x.1) (increment η (U t) x) ≤ FrontPair.cost η U (t,x) := by
  apply (phi_le _ _).trans
  simp only [FrontPair.cost,depth,radius_eq p q]
  split
  · rw [inv_one,abs_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x.1.2)),one_div]
  linarith

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

variable {B F ε : ℝ}

theorem motion (a : Ready r i η (2*P₀) A C v G)
    (p : 0 < η) (z : 0 < Z₀) (b : 0 < P₀) (w : Variation.Weight ε v)
    (c : 0 ≤ C) (f : 0 ≤ F) (l : 0 ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Y × Y)
    (α : ℝ)
    (kh : rectangle η η (x.2-x.1) ≤ B * FrontPair.J η (x.2-x.1))
    (fh : ‖x.1.2‖ ≤ 2*P₀ → |flowChange η (speciesFlow r i t) x| ≤
      F * FrontPair.J η (x.2-x.1) * (1 + strip η (t,x.1.1)/η))
    (gh : ∀ q : Space, 0 < ‖q‖ → ‖q‖ ≤ 2*P₀ →
      |applied r i G (t,x.1.1) q| ≤ beta x.1.1 * v ‖q‖ * (C * (1 + strip η (t,x.1.1)/η))) :
    let U := speciesPhase r i
    Radial.ringCut Z₀ P₀ (2*η) x.1 *
      (applied r i G (t,x.1.1) x.1.2 * rectangle η η (x.2-x.1) +
        G ((t,x.1.1),x.1.2) * flowChange η (speciesFlow r i t) x) *
      phi (depth α η x.1) (increment η (U t) x) ≤
      (C*B+2*F) * (ordinary (2*P₀+1) η v U t x + singularPart (2*P₀+1) η v U t x) := by
  dsimp only
  by_cases s : Radial.ringCut Z₀ P₀ (2*η) x.1 = 0
  · rw [s,zero_mul,zero_mul]
    exact mul_nonneg (by positivity) (add_nonneg (ordinary_pos w ..) (singular_pos w _ p ..))
  have e := Radial.annulus z b (show 0 < 2*η by positivity)
  have h : 2*η ≤ ‖x.1.2‖ := le_of_not_gt fun y => s (e.off _ y)
  have m : ‖x.1.2‖ ≤ 2*P₀ := le_of_not_gt fun y => s (e.cap _ y)
  rw [singular_eq,ordinary,ite_eq_left (by linarith : ‖x.1.2‖ < 2*P₀+1)]
  have g : G ((t,x.1.1),x.1.2) ≤ 2 * Variation.base v x.1 := by
    rw [Variation.base,← mul_assoc]
    exact a.major _ ht _
  exact convective (Radial.unit_bound ..) (a.nonneg _ ht x.1) g (w.base_nonneg _)
    (rectangle_nonneg p p _) (FrontPair.J_pos _ _) (div_nonneg (strip_nonneg ..) p.le)
    (by unfold phi; positivity) (phi_cost p (by linarith) _ _) c f l kh (fh m)
    (gh _ (by linarith) m)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
