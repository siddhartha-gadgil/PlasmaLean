/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRun
public import PlasmaLean.Design.CircularWallTrialLimit

/-! # An exact translated invariant curve on a smaller strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem wall_solve {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
    (pe' : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε γ s ≤ 1/4) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P : Angles → Angles} {Z X : ℂ → Angles} {v : Angles}
      {Ω b d a e J R σ : ℝ},
      (∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖) →
      WallTrial P Z X v Ω (b+6*σ) (d-a) e →
      (∀ Y w t E, b ≤ t → t ≤ b+6*σ → WallTrial P Z Y w Ω t d E →
        ∃ B, CanonicalData P Y Ω t M ε B J R) →
      s < b → 0 ≤ e → 0 < σ → σ ≤ 1 → 0 < a → a ≤ R →
      wallError M K J*e ≤ σ^42/2^44 → wallMove M K*e ≤ a*σ^22/2 →
      ∃ Y w, WallTrial P Z Y w Ω b d 0 := by
  obtain ⟨K,hk,run⟩ := wall_run hm pg pe' sm ps us small
  refine ⟨K,hk,?_⟩
  intro P Z X v Ω b d a e J R σ lb start uniform ls pe p u pa ar err mv
  obtain ⟨Y,w,_,_,tr,steps⟩ := run lb start uniform ls pe p u pa ar err mv
  apply wall_trial_limit (ps.trans ls) p pa tr steps (pa.trans_le ar)
  intro n z hz x hx
  have low : b ≤ width b σ n := by unfold width; linarith [cut_pos p n]
  have high : width b σ n ≤ b+6*σ := by unfold width; linarith [cut_le p n]
  obtain ⟨_,data⟩ := uniform _ _ _ _ low high ((tr n).weaken (sub_le_self _ (cut_pos pa n).le))
  exact (data.tube z (hz.trans_le low) x hx).1.continuousAt

theorem WallTrial.exact_return {P : Angles → Angles} {Z X : ℂ → Angles}
    {v : Angles} {Ω b d : ℝ} (h : WallTrial P Z X v Ω b d 0)
    {z : ℂ} (hz : |z.im| < b) : P (X z)+v = X (z+Ω) :=
  sub_eq_zero.mp (norm_le_zero_iff.mp (h.small z hz))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
