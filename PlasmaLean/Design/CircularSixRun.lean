/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixMotion
public import PlasmaLean.Design.CircularSixSchedule

/-! # Summable iteration with separate real and complex margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem run_six_restart {T : Plane → Plane} {H I : ℝ → ℝ}
    (hit : Persist.IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ α : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M (b+6*σ) (d-a) e → CloseGraph X H I α →
      (∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
        StepData P Y q Ω v M K γ E J R ∧ Reality P Y q) →
      0 ≤ e → 0 < σ → σ ≤ 1 → 0 < b → 0 < a → a ≤ R → α+a ≤ δ →
      sixCost M K L J * e ≤ (budget σ)^8/2^34 →
      radiusCost M K * e ≤ a*(budget σ)^5/2 →
      ∃ Y : ℕ → ℂ → Angles, Y 0 = X ∧ (∀ n, Trial P (Y n) q H I Ω γ M
        (width b σ n) (d-cut a n) (sixError e n)) ∧
        (∀ n, CloseGraph (Y n) H I (α+a-cut a n)) ∧
        ∀ n, ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z - Y n z‖ ≤ cut a n/2 := by
  obtain ⟨δ,L,pδ,pl,step⟩ := step_six hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ α agree hf pg start near uniform pe ps unit pb pa ar ad err mv
  let State := fun n => {Z : ℂ → Angles // Trial P Z q H I Ω γ M
    (width b σ n) (d-cut a n) (sixError e n) ∧ CloseGraph Z H I (α+a-cut a n)}
  have go (n : ℕ) (x : State n) : ∃ y : State (n+1),
      ∀ z : ℂ, |z.im| < b → ‖y.val z - x.val z‖ ≤ cut a n/2 := by
    have p := cut_pos ps n
    have u := (cut_le ps n).trans unit
    have pc := cut_pos pa n
    have ca := cut_le pa n
    have pn : 0 ≤ sixError e n := by unfold sixError; positivity
    have lt : 3*cut σ n < width b σ n := by unfold width; linarith
    obtain ⟨data,re⟩ := uniform _ _ _ (by unfold width; positivity)
      (x.property.1.weaken (sub_le_self _ pc.le))
    have mo : shiftCost M K (sixError e n) (cut σ n) ≤ cut a n/2 := six_motion pe ps pa mv n
    obtain ⟨pd,ds,_⟩ := budget_bounds p u
    have rad : stepRadius M K (sixError e n) (budget (cut σ n)) ≤ cut a n/2 :=
      ((div_le_iff₀ pd).mp mo).trans (mul_le_of_le_one_right (by positivity) (ds.trans u))
    obtain ⟨Y,y,cl,m⟩ := step agree hf pg x.property.1 x.property.2 data re pn p u lt
      (by linarith) (by linarith)
    refine ⟨⟨Y,?_⟩,fun z hz => (m z (by unfold width; linarith)).trans rad⟩
    rw [width_next,cut_succ a n]
    have y' := y.weaken (D := d-cut a n/2) (by linarith)
    refine ⟨{ y' with small := ?_ },fun t => (cl.1 t).trans (by linarith),
      fun t => (cl.2 t).trans (by linarith)⟩
    intro z hz
    exact (y'.small z hz).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (six_schedule pe ps err n) pg.le) (by positivity))
  choose f advance using go
  let seq : ∀ n, State n := Nat.rec (motive := State)
    ⟨X,by simpa [width,cut,sixError] using And.intro start near⟩ f
  exact ⟨fun n => (seq n).val,rfl,fun n => (seq n).property.1,fun n => (seq n).property.2,
    fun n => advance n (seq n)⟩

theorem run_six_uniform {T : Plane → Plane} {H I : ℝ → ℝ}
    (hit : Persist.IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M (b+6*σ) (d-a) e → CloseGraph X H I 0 →
      (∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
        StepData P Y q Ω v M K γ E J R ∧ Reality P Y q) →
      0 ≤ e → 0 < σ → σ ≤ 1 → 0 < b → 0 < a → a ≤ R → a ≤ δ →
      sixCost M K L J * e ≤ (budget σ)^8/2^34 →
      radiusCost M K * e ≤ a*(budget σ)^5/2 →
      ∃ Y : ℕ → ℂ → Angles, Y 0 = X ∧ (∀ n, Trial P (Y n) q H I Ω γ M
        (width b σ n) (d-cut a n) (sixError e n)) ∧
        (∀ n, CloseGraph (Y n) H I (a-cut a n)) ∧
        ∀ n, ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z - Y n z‖ ≤ cut a n/2 := by
  obtain ⟨δ,L,pδ,pl,run⟩ := run_six_restart hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ agree hf pg start near uniform pe ps unit pb pa ar ad err mv
  simpa only [zero_add] using run agree hf pg start near uniform pe ps unit pb pa ar
    (by simpa only [zero_add] using ad) err mv

theorem run_six {T : Plane → Plane} {H I : ℝ → ℝ}
    (hit : Persist.IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M (b+6*σ) (d-a) e → CloseGraph X H I 0 →
      (∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
        StepData P Y q Ω v M K γ E J R ∧ Reality P Y q) →
      0 ≤ e → 0 < σ → σ ≤ 1 → 0 < b → 0 < a → a ≤ R → a ≤ δ →
      sixCost M K L J * e ≤ (budget σ)^8/2^34 →
      radiusCost M K * e ≤ a*(budget σ)^5/2 →
      ∃ Y : ℕ → ℂ → Angles, (∀ n, Trial P (Y n) q H I Ω γ M
        (width b σ n) (d-cut a n) (sixError e n)) ∧
        (∀ n, CloseGraph (Y n) H I (a-cut a n)) ∧
        ∀ n, ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z - Y n z‖ ≤ cut a n/2 := by
  obtain ⟨δ,L,pδ,pl,run⟩ := run_six_uniform hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ agree hf pg start near uniform pe ps unit pb pa ar ad err mv
  obtain ⟨Y,_,rest⟩ := run agree hf pg start near uniform pe ps unit pb pa ar ad err mv
  exact ⟨Y,rest⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
