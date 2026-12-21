/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixRun
public import PlasmaLean.Design.CircularSixLimit
public import PlasmaLean.Design.CircularSixStart

/-! # Convergence with quantitative real position and slope control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem solve_six {T : Plane → Plane} {H I : ℝ → ℝ}
    (hit : Persist.IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M (b+6*σ) (d-a) e → (∀ t : ℝ, X t = Persist.center H I t) →
      (∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
        StepData P Y q Ω v M K γ E J R ∧ Reality P Y q) →
      1 ≤ M → 0 ≤ e → 0 < σ → σ ≤ 1 → 0 < b → 0 < a → a ≤ R → a ≤ δ →
      sixCost M K L J * e ≤ (budget σ)^8/2^34 →
      radiusCost M K * e ≤ a*(budget σ)^5/2 →
      ∃ Z : ℂ → Angles, Trial P Z q H I Ω γ M b d 0 ∧ CloseGraph Z H I a ∧
        ∀ z : ℂ, |z.im| < b → P (Z z) = Z (z+Ω) := by
  obtain ⟨δ,L,pδ,pl,run⟩ := run_six hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ agree hf pg start re uniform hm pe ps unit pb pa ar ad err mv
  obtain ⟨Y,T,near,steps⟩ := run agree hf pg start (start.close_zero (by positivity) re)
    uniform pe ps unit pb pa ar ad err mv
  have cont (n : ℕ) (z : ℂ) (hz : |z.im| < b) :
      ∀ x ∈ Metric.closedBall (Y n z) R, ContinuousAt P x := by
    have lt : b < width b σ n := by unfold width; linarith [cut_pos ps n]
    obtain ⟨h,_⟩ := uniform _ _ _ (pb.trans lt)
      ((T n).weaken (sub_le_self _ (cut_pos pa n).le))
    exact fun x hx => (h.tube z (hz.trans lt) x hx).1.continuousAt
  obtain ⟨Z,trial,lim⟩ := six_limit pb ps pa pg hm T steps (pa.trans_le ar) cont
  refine ⟨Z,trial,⟨?_,?_⟩,fun z hz => (lim z hz).1⟩
  · intro t
    exact le_of_tendsto (((lim t (by simp [pb])).2.1).sub_const _).norm
      (Eventually.of_forall fun n => ((near n).1 t).trans (sub_le_self _ (cut_pos pa n).le))
  · intro t
    exact le_of_tendsto (((lim t (by simp [pb])).2.2).sub_const _).norm
      (Eventually.of_forall fun n => ((near n).2 t).trans (sub_le_self _ (cut_pos pa n).le))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
