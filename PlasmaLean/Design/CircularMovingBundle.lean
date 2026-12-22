/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCovector

/-! # The angular components of the field one-form on the complex sweep -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


variable {W : Set ℝ} {U S : Set Angles} {Y : ℝ → ℂ → Angles}
  {γ b D δ : ℝ}

theorem PinnedStrip.covectors {W : Set ℝ} {U S : Set Angles}
    {Y : ℝ → ℂ → Angles} {γ b D δ : ℝ} {T : Plane → Plane}
    {G L : ℂ × Angles → Vector3} {O : Set (ℂ × Angles)}
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (win : ∀ y ∈ W, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6)
    (ins : ∀ y ∈ W, ∀ z ∈ U, |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ O)
    {A M : ℝ} (pa : 0 ≤ A) (pm : 0 ≤ M) (tm : ∀ z ∈ U, ‖z.2‖ ≤ M)
    (sl : ∀ y ∈ W, ∀ t : ℂ, |t.im| < b → ‖deriv (Y (offset d y)) t‖ ≤ A)
    (ag : SweepChart O M G) (al : SweepChart O M L)
    {ρ : ℝ} (pr : 0 < ρ) (sub : ∀ z ∈ S, ball z ρ ⊆ U) :
    ∀ v : Angles,
      SweepLip W S (fun y => covector (sweepLift d Y G y) (sweepLift d Y L y) v) ∧
      ∀ y ∈ W, AnalyticOnNhd ℂ (covector (sweepLift d Y G y) (sweepLift d Y L y) v) S := by
  have ak := h.sweep_analytic (G := G) win (U := U) fun y wy z uz =>
    ⟨(ins y wy z uz).1,ag.analytic _ (ins y wy z uz).2⟩
  have ab := h.sweep_analytic (G := L) win (U := U) fun y wy z uz =>
    ⟨(ins y wy z uz).1,al.analytic _ (ins y wy z uz).2⟩
  have k := h.sweep win ins pa pm tm sl ag.bd ag.lip
  have g := h.sweep win ins pa pm tm sl al.bd al.lip
  intro v
  refine ⟨k.covector g ak pr sub v,?_⟩
  intro y wy z sz
  have uz := sub z sz (mem_ball_self pr)
  exact covector_analytic (ak y wy z uz) (ab y wy z uz) v

namespace SweepLip

theorem prod {E J : Type} [NormedAddCommGroup E] [NormedAddCommGroup J]
    {P : ℝ → Angles → E} {Q : ℝ → Angles → J} (a : SweepLip W S P) (b : SweepLip W S Q) :
    SweepLip W S (fun y z => (P y z,Q y z)) := by
  obtain ⟨M,pm,bd,lip⟩ := a
  obtain ⟨N,pn,bd',lip'⟩ := b
  refine ⟨max M N,pm.trans (le_max_left _ _),?_,?_⟩
  · intro y hy z hz
    rw [Prod.norm_def]
    exact max_le_max (bd y hy z hz) (bd' y hy z hz)
  intro y hy x hx z hz
  rw [Prod.mk_sub_mk,Prod.norm_def]
  exact max_le ((lip y hy x hx z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    ((lip' y hy x hx z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

end SweepLip

theorem MetricLip.packet {m : ℝ → ComplexMetric} (h : MetricLip W S m)
    {P : ℝ → Angular} (p : SweepLip W S P) (t : ℝ) :
    SweepLip W S (fun y z => ((m y).a z,(m y).b z,(m y).c z,(m y).e z,P y z,(t:ℂ))) := by
  have const : SweepLip W S (fun _ _ => (t:ℂ)) := by
    refine ⟨‖(t:ℂ)‖,norm_nonneg _,fun _ _ _ _ => le_rfl,?_⟩
    intro y hy x hx z hz
    rw [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (abs_nonneg _)
  exact h.1.prod (h.2.1.prod (h.2.2.1.prod (h.2.2.2.prod (p.prod const))))

end Persist
end PlasmaLean.Circular.Construction.Flow
