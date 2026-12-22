/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTrial
public import PlasmaLean.Design.CircularWallSchedule
public import PlasmaLean.Design.CircularWallAddTranslation

/-! # Iteration of the canonical return with two translation parameters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem wall_run {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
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
      ∃ (Y : ℕ → ℂ → Angles) (w : ℕ → Angles), Y 0 = X ∧ w 0 = v ∧
        (∀ n, WallTrial P Z (Y n) (w n) Ω (width b σ n) (d-cut a n) (wallErr e n)) ∧
        ∀ n, ‖w (n+1)-w n‖ ≤ cut a n/2 ∧
          ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z-Y n z‖ ≤ cut a n/2 := by
  obtain ⟨K,hk,step⟩ := canonical_step hm pg pe' sm ps us small
  refine ⟨K,hk,?_⟩
  intro P Z X v Ω b d a e J R σ lb start uniform ls pe p u pa ar err mv
  let State := fun n => {q : (ℂ → Angles) × Angles //
    WallTrial P Z q.1 q.2 Ω (width b σ n) (d-cut a n) (wallErr e n)}
  have go (n : ℕ) (x : State n) : ∃ y : State (n+1),
      ‖y.val.2-x.val.2‖ ≤ cut a n/2 ∧
      ∀ z : ℂ, |z.im| < b → ‖y.val.1 z-x.val.1 z‖ ≤ cut a n/2 := by
    have pc := cut_pos p n
    have uc := (cut_le p n).trans u
    have pc' := cut_pos pa n
    have ca := cut_le pa n
    have pn : 0 ≤ wallErr e n := by unfold wallErr; positivity
    have low : b ≤ width b σ n := by unfold width; linarith
    have high : width b σ n ≤ b+6*σ := by unfold width; linarith [cut_le p n]
    obtain ⟨B,data⟩ := uniform _ _ _ _ low high (x.property.weaken (sub_le_self _ pc'.le))
    have h := data.add_translation x.property.vr x.property.small
    have mo : wallMove M K*wallErr e n/(cut σ n)^21/cut σ n ≤ cut a n/2 := by
      convert wall_motion pe p pa mv n using 1
      ring
    have rad := ((div_le_iff₀ pc).mp mo).trans (mul_le_of_le_one_right (by positivity) uc)
    obtain ⟨q,Y,rq,bq,pin,per,re,move⟩ := step lb h (ls.trans_le low) pn pc uc
      (by unfold width; linarith) (by linarith)
    refine ⟨⟨(Y,x.val.2+q),?_⟩,by simpa using bq.trans rad,
      fun z hz => (move z (by unfold width; linarith)).2.1.trans rad⟩
    rw [width_next,cut_succ a n]
    have next := (x.property.next pc uc rq bq pin per re move).weaken
      (D := d-cut a n/2) (by linarith)
    exact {next with small := fun z hz => (next.small z hz).trans (wall_schedule pe p err n)}
  choose f advance using go
  let seq : ∀ n, State n := Nat.rec (motive := State)
    ⟨(X,v),by simpa [width,cut,wallErr] using start⟩ f
  exact ⟨fun n => (seq n).val.1,fun n => (seq n).val.2,rfl,rfl,
    fun n => (seq n).property,fun n => advance n (seq n)⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
