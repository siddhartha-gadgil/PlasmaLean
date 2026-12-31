/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonSchedule

/-! # All Newton iterates on a common half-strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

/-- At step `n` the curve and its derivative have each used at most
`a - cut a n` of the available displacement. -/
structure Stage (P : Angles → Angles) (X : ℂ → Angles) (Ω w s e d a : ℝ)
    (n : ℕ) (Z : ℂ → Angles) : Prop where
  curve : StripCurve Z (widthAt w d n)
  bounds : ∀ z : ℂ, |z.im| < widthAt w d n →
    ‖Z z-X z‖ ≤ a-cut a n ∧ ‖deriv Z z-deriv X z‖ ≤ a-cut a n ∧
    ‖P (Z z)-Z (z+Ω)‖ ≤ s*errorAt e n

variable {V : Set Angles} {P : Angles → Angles} {ρ : Angles → ℂ}
  {X₀ X Z : ℂ → Angles} {Ω b₀ w s σ m c ε C e d a : ℝ}

theorem Near.middle {b : ℝ} (near : Near X X₀ w (σ/2)) (sub : b ≤ w)
    (pa : 0 ≤ a) (small : a ≤ σ/4)
    (bound : ∀ z : ℂ, |z.im| < b → ‖Z z-X z‖ ≤ a ∧ ‖deriv Z z-deriv X z‖ ≤ a) :
    Near Z X₀ b σ := by
  have h := near.compose sub pa pa (by linarith) (by linarith) bound
  rwa [mul_div_cancel₀ σ (by norm_num : (2:ℝ) ≠ 0)] at h

theorem Stage.near {n : ℕ} (h : Stage P X Ω w s e d a n Z)
    (p : Plan w σ ε C e d a) (initial : Near X X₀ w (σ/2)) :
    Near Z X₀ (widthAt w d n) σ := by
  apply initial.middle (p.widths n).2.1 p.pos p.close
  have le : a-cut a n ≤ a := sub_le_self _ (by have := p.pos; unfold cut; positivity)
  intro z hz
  obtain ⟨mv,sl,_⟩ := h.bounds z hz
  exact ⟨mv.trans le,sl.trans le⟩

theorem Plan.run (plan : Plan w σ ε C e d a) (step : Step σ m c ε C)
    (hs : 0 < s) (us : s ≤ 1) (ann : Annulus V P ρ)
    (g : Scaled V P ρ X₀ Ω b₀ σ m s) (freq : Cubic Ω (s*c))
    (le : w ≤ b₀) (x : StripCurve X w) (near : Near X X₀ w (σ/2))
    (err : ∀ z : ℂ, |z.im| < w → ‖P (X z) - X (z+Ω)‖ ≤ s*e) :
    ∃ Y : ℕ → ℂ → Angles, (∀ n, Stage P X Ω w s e d a n (Y n)) ∧
      ∀ n, ∀ z : ℂ, |z.im| < w/2 → ‖Y (n+1) z-Y n z‖ ≤ cut a n/2 := by
  let State := fun n => {Z : ℂ → Angles // Stage P X Ω w s e d a n Z}
  have go (n : ℕ) (t : State n) : ∃ u : State (n+1),
      ∀ z : ℂ, |z.im| < w/2 → ‖u.val z - t.val z‖ ≤ cut a n/2 := by
    have h := t.property
    obtain ⟨_,sub,u,lt⟩ := plan.widths n
    have p := cut_pos plan.first n
    obtain ⟨pe,sm⟩ := plan.eligible n
    obtain ⟨Y,y,_,bd⟩ := step hs us ann g freq (sub.trans le) h.curve (h.near plan near)
      p u lt pe sm (fun z hz => (h.bounds z hz).2.2)
    rw [← widthAt_next] at y bd
    obtain ⟨mv,sl⟩ := plan.change n
    have next : Stage P X Ω w s e d a (n+1) Y := by
      refine ⟨y,?_⟩
      intro z hz
      have h' : |z.im| < widthAt w d n := by rw [widthAt_next] at hz; linarith
      obtain ⟨_,u,v,r⟩ := bd z hz
      obtain ⟨f,k,_⟩ := h.bounds z h'
      rw [cut_succ]
      refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add (u.trans mv) f).trans (le_of_eq (by ring))),
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          ((add_le_add (v.trans sl) k).trans (le_of_eq (by ring))),r.trans ?_⟩
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left (plan.quadratic n) hs.le)
    exact ⟨⟨Y,next⟩,fun z hz => (bd z (hz.trans_le (plan.widths _).1)).2.1.trans mv⟩
  choose f move using go
  have start : Stage P X Ω w s e d a 0 X := by
    constructor
    · simpa [widthAt,cut] using x
    simpa [widthAt,cut,errorAt] using err
  let seq : ∀ n, State n := Nat.rec (motive := State) ⟨X,start⟩ f
  exact ⟨fun n => (seq n).val,fun n => (seq n).property,fun n => move n (seq n)⟩

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
