/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeGradient

/-! # One charged wedge family for every pair of scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

/-- The coefficient cut, its support and every bound are chosen before
the field smoothing scale and the momentum weight scale. -/
structure Setup (i : Fin 6) (α R : ℝ) where
  K : ℝ≥0
  lip : LipschitzWith K (star r i)
  B : ℝ
  cap : R ≤ B
  size : (K:ℝ) ≤ B
  field : ‖charges e i‖ * (D + drivenEnvelope e M P D T par) + (K:ℝ) ≤ B
  force : 2 * (‖charges e i‖ * (D + drivenEnvelope e M P D T par)) ≤ B
  cut : Corrector α B
  rate : ∀ s, 0 < s → angle i s = α / s^3

theorem make (i : Fin 6) {α : ℝ} (p : 0 < α) (j : ∀ s, 0 < s → angle i s = α/s^3)
    (R : ℝ) : Nonempty (Setup r i α R) := by
  obtain ⟨K,k⟩ := star_lip r i
  let E := ‖charges e i‖ * (D + drivenEnvelope e M P D T par)
  let B := max 1 (max R (max (K:ℝ) (max (E+K) (2*E))))
  obtain ⟨a⟩ := Corrector.exists_cut p (show 1 ≤ B from le_max_left _ _)
  have u : max R (max (K:ℝ) (max (E+K) (2*E))) ≤ B := le_max_right _ _
  have m := (le_max_right _ _).trans u
  have v := (le_max_right _ _).trans m
  exact ⟨K,k,B,(le_max_left _ _).trans u,(le_max_left _ _).trans m,
    (le_max_left _ _).trans v,(le_max_right _ _).trans v,a,j⟩

namespace Setup

variable {r} {i : Fin 6} {α R ε h : ℝ} (s : Setup r i α R)

def zeta (ε h : ℝ) := probe s.cut ε (blur (star r i) h)

theorem field_error (p : 0 ≤ h) (x : ℝ × ℝ) :
    ‖star r i x - blur (star r i) h x‖ ≤ s.B * h :=
  (blur_error s.lip p x).trans (mul_le_mul_of_nonneg_right s.size p)

theorem field_bound (p : 0 ≤ h) (q : h ≤ 1) (x : ℝ × ℝ) :
    ‖blur (star r i) h x‖ ≤ s.B := by
  have a := (blur_error s.lip p x).trans (mul_le_of_le_one_right s.K.coe_nonneg q)
  have b := norm_sub_norm_le (blur (star r i) h x) (star r i x)
  rw [norm_sub_rev] at b
  linarith only [a,b,star_bound r i x,s.field]

theorem field_deriv (h : ℝ) (x : ℝ × ℝ) : ‖fderiv ℝ (blur (star r i) h) x‖ ≤ s.B :=
  (norm_fderiv_le_of_lipschitz ℝ (blur_lipschitz s.lip h)).trans s.size

theorem smooth (ε : ℝ) (p : 0 < h) (x : ℝ × ℝ) {y : Space} (u : 0 < ‖y‖) :
    ContDiffAt ℝ ∞ (s.zeta ε h) (x,y) :=
  probe_smooth s.cut (blur_smooth s.lip p) u x ε

theorem sandwich (ε : ℝ) (p : 0 ≤ h) (q : h ≤ 1) (x : ℝ × ℝ) (y : Space) :
    3/4*w ε ‖y‖ ≤ s.zeta ε h (x,y) ∧ s.zeta ε h (x,y) ≤ 5/4*w ε ‖y‖ :=
  probe_bounds s.cut (s.field_bound p q x) ε y

theorem grad (p : 0 ≤ h) (q : h ≤ 1) (x : ℝ × ℝ) (a : 0 < ε) (b : ε ≤ 1) :
    IntegrableOn (fun y => ‖fderiv ℝ (fun z => s.zeta ε h (x,z)) y‖) (ball (0:Space) R) ∧
    (∫ y in ball (0:Space) R, ‖fderiv ℝ (fun z => s.zeta ε h (x,z)) y‖) ≤
      gradientConstant s.cut * (1+log (1/ε)) :=
  gradient s.cut s.cap (s.field_bound p q x) a b

theorem grad_weighted {M : ℝ} {m : Space → ℝ} (p : 0 ≤ h) (q : h ≤ 1) (x : ℝ × ℝ)
    (a : 0 < ε) (b : ε ≤ 1) (n : 0 ≤ M) (f : Measurable m) (j : ∀ y, m y ∈ Icc 0 M) :
    IntegrableOn (fun y => ‖fderiv ℝ (fun z => s.zeta ε h (x,z)) y‖ * m y) (ball (0:Space) R) ∧
    (∫ y in ball (0:Space) R, ‖fderiv ℝ (fun z => s.zeta ε h (x,z)) y‖ * m y) ≤
      gradientConstant s.cut * M * (1+log (1/ε)) :=
  gradient_weighted s.cut s.cap (s.field_bound p q x) a b n f j

end Setup

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
