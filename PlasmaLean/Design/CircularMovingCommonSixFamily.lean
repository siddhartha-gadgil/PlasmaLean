/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSixLift

/-! # Uniform constants for restarting the analytic rotation iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

open RotationSeries


open CoilControl

theorem uniform_pinned {γ M N c A s d : ℝ}
    (pg : 0 < γ) (pn : 0 ≤ N) (tm : N+8 ≤ M) (pc : 0 < c)
    (pa : 0 < A) (ps : 0 < s) (pd : 0 < d) (md : d ≤ 1/8) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧
    ∀ {T : Plane → Plane} {ρ : Plane → ℝ} {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {f : ℝ → ℝ} {H : ℝ ≃o ℝ} {Ω σ r : ℝ},
      HolPatch (band f r) T ρ P q → Preserves (band f r) T ρ → IntersectionData T H (f ∘ H) →
      AnalyticOnNhd ℝ f univ → Function.Periodic f (2*π) →
      AnalyticOnNhd ℝ (fun t => H t) univ → (∀ t, H (t+2*π) = H t+2*π) →
      (∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3) → (∀ t, |deriv (f ∘ H) t| ≤ N) →
      0 < r → |σ| = 1 →
      (∀ z ∈ band f r, c < σ * deriv (fun t => (T (z.1,t)).1) z.2) →
      (∀ t : ℝ, X t = center H (f ∘ H) t) →
      (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) →
      (∀ z : ℂ, |z.im| < s → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ A) →
      (∀ t, T (H t,f (H t)) = (H (t+Ω),f (H (t+Ω)))) →
      (∀ t x, dist x (H t,f (H t)) ≤ d → x ∈ band f r) →
      (∀ t : ℝ, ∀ y ∈ closedBall (center H (f ∘ H) t) (2*M*d), RotationSeries.Patch P q y M) →
      Ω/(2*π) ∈ retained γ 6 →
      ∃ δ : ℝ, 0 < δ ∧ ∃ Y, PinnedStrip T H f Ω γ r b D δ Y ∧
        ∀ ω : ℝ, |ω-Ω| < δ ∧ ω/(2*π) ∈ retained γ 6 →
          ∀ z : ℂ, |z.im| < b → ‖deriv (Y ω) z‖ ≤ 4+N := by
  let w := min (s/2) (min (d/2/A) (d/2/(A/(s/2))))
  have pw : 0 < w := by unfold w; positivity
  have ws : w ≤ s/2 := min_le_left _ _
  have sd : A*w ≤ d/2 := (le_div_iff₀' pa).mp ((min_le_right _ _).trans (min_le_left _ _))
  have sd' : A/(s/2)*w ≤ d/2 :=
    (le_div_iff₀' (by positivity : 0 < A/(s/2))).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨w/3,pinnedCost M (commonShear M γ c) w γ N,by positivity,pinnedCost_pos pw pn,?_⟩
  intro T ρ P q X f H Ω σ r h area hit af pf ah dh low high pr sg vert re per hol rot stay patch freq
  obtain ⟨base,lip⟩ := common_trial (γ := γ) (M := M) (I := f ∘ H) h rot re per ps pa.le hol pw ws sd sd'
    (fun t y hy => (patch t y (closedBall_subset_closedBall (by nlinarith) hy)).dp)
  have prep := common_six h area hit low high sg pc vert pg pw pd md tm re base rot lip stay patch
  have dt (z) (hz : z ∈ band f r) : DifferentiableAt ℝ T z := by
    have e : T = fun u => ((P (embedPoint u)).1.re,(P (embedPoint u)).2.re) := by
      funext u
      rw [h.agree]
      rfl
    have a : DifferentiableAt ℝ (fun u => P (embedPoint u)) z :=
      ((h.ap z hz).differentiableAt.restrictScalars ℝ).comp z Cauchy.base.differentiableAt
    rw [e]
    exact (Complex.reCLM.differentiableAt.comp z a.fst).prodMk
      (Complex.reCLM.differentiableAt.comp z a.snd)
  exact prep.pinned high af pf ah dh low pc pr dt vert freq

end Persist
end PlasmaLean.Circular.Construction.Flow
