/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixRun
public import PlasmaLean.Design.CircularSixLimit
public import PlasmaLean.Design.CircularSixStart

/-! # Uniform complex displacement of section curves at nearby rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem solve_six_restart {T : Plane → Plane} {H I : ℝ → ℝ}
    (hit : Persist.IntersectionData T H I) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ α : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M (b+6*σ) (d-a) e → CloseGraph X H I α →
      (∀ Y v E, 0 < v → Trial P Y q H I Ω γ M v d E →
        StepData P Y q Ω v M K γ E J R ∧ Reality P Y q) →
      1 ≤ M → 0 ≤ e → 0 < σ → σ ≤ 1 → 0 < b → 0 < a → a ≤ R → α+a ≤ δ →
      sixCost M K L J * e ≤ (budget σ)^8/2^34 →
      radiusCost M K * e ≤ a*(budget σ)^5/2 →
      ∃ Z : ℂ → Angles, Trial P Z q H I Ω γ M b d 0 ∧ CloseGraph Z H I (α+a) ∧
        ∀ z : ℂ, |z.im| < b → P (Z z) = Z (z+Ω) ∧ ‖Z z-X z‖ ≤ a := by
  obtain ⟨δ,L,pδ,pl,run⟩ := run_six_restart hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ α agree hf pg start re uniform hm pe ps unit pb pa ar ad err mv
  obtain ⟨Y,init,T,near,steps⟩ := run agree hf pg start re
    uniform pe ps unit pb pa ar ad err mv
  have cont (n : ℕ) (z : ℂ) (hz : |z.im| < b) :
      ∀ x ∈ Metric.closedBall (Y n z) R, ContinuousAt P x := by
    have lt : b < width b σ n := by unfold width; linarith [cut_pos ps n]
    obtain ⟨h,_⟩ := uniform _ _ _ (pb.trans lt)
      ((T n).weaken (sub_le_self _ (cut_pos pa n).le))
    exact fun x hx => (h.tube z (hz.trans lt) x hx).1.continuousAt
  obtain ⟨Z,trial,lim⟩ := six_limit pb ps pa pg hm T steps (pa.trans_le ar) cont
  have moves (z : ℂ) (hz : |z.im| < b) (n : ℕ) : ‖Y n z - X z‖ ≤ a-cut a n := by
    induction n with
    | zero => simp [init,cut]
    | succ n ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Y n z) _).trans ?_
      rw [cut_succ]
      linarith [steps n z hz]
  refine ⟨Z,trial,⟨?_,?_⟩,fun z hz => ⟨(lim z hz).1,?_⟩⟩
  · intro t
    exact le_of_tendsto (((lim t (by simp [pb])).2.1).sub_const _).norm
      (Eventually.of_forall fun n => ((near n).1 t).trans (sub_le_self _ (cut_pos pa n).le))
  · intro t
    exact le_of_tendsto (((lim t (by simp [pb])).2.2).sub_const _).norm
      (Eventually.of_forall fun n => ((near n).2 t).trans (sub_le_self _ (cut_pos pa n).le))
  · exact le_of_tendsto (((lim z hz).2.1).sub_const _).norm
      (Eventually.of_forall fun n => (moves z hz n).trans (sub_le_self _ (cut_pos pa n).le))

theorem solve_six_uniform {T : Plane → Plane} {H I : ℝ → ℝ}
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
        ∀ z : ℂ, |z.im| < b → P (Z z) = Z (z+Ω) ∧ ‖Z z-X z‖ ≤ a := by
  obtain ⟨δ,L,pδ,pl,solve⟩ := solve_six_restart hit
  refine ⟨δ,L,pδ,pl,?_⟩
  intro P q X Ω γ M K J R b d a e σ agree hf pg start re uniform hm pe ps unit pb pa ar ad err mv
  simpa only [zero_add] using solve agree hf pg start (start.close_zero (by positivity) re)
    uniform hm pe ps unit pb pa ar (by simpa only [zero_add] using ad) err mv

end RotationSeries

namespace Persist
open Metric

open RotationSeries

def PersistsUniform (S : Set Plane) (T : Plane → Plane) (ρ : Plane → ℝ)
    (H I : ℝ → ℝ) (Ω : ℝ) :=
  ∀ γ : ℝ, 0 < γ → ∃ (P : Angles → Angles) (q : Angles → ℂ) (X : ℂ → Angles) (b D : ℝ),
    HolPatch S T ρ P q ∧ 0 < b ∧ 0 < D ∧ (∀ t : ℝ, X t = center H I t) ∧
    (∀ z : ℂ, |z.im| < b → AnalyticAt ℂ X z ∧ P (X z) = X (z+Ω)) ∧ ∀ᶠ ω : ℝ in 𝓝 Ω,
      ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z : ℂ → Angles, (∀ t : ℝ, RealPair (Z t)) ∧ Periods P Z q ∧
        CloseGraph Z H I (D*|ω-Ω|) ∧ ∀ z : ℂ, |z.im| < b →
          DifferentiableAt ℂ Z z ∧ P (Z z) = Z (z+ω) ∧ ‖Z z-X z‖ ≤ D*|ω-Ω|

theorem persists_uniform {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
    {H I : ℝ → ℝ} {Ω : ℝ}
    (prep : PreparedGraph S T ρ H I Ω) (hit : IntersectionData T H I) :
    PersistsUniform S T ρ H I Ω := by
  intro γ pg
  obtain ⟨P,q,X,h,re,init⟩ := prep
  obtain ⟨M,K,J,R,d,w,C,hm,pr,pd,_,pw,pc,hol,start,uniform⟩ := init γ pg
  obtain ⟨δ,L,pδ,_,solve⟩ := solve_six_uniform hit
  let σ := min (w/12) 1
  have ps : 0 < σ := by unfold σ; positivity
  have unit : σ ≤ 1 := min_le_right _ _
  have bd : 0 < RotationSeries.budget σ := (budget_bounds ps unit).1
  let b := w/2
  have pb : 0 < b := half_pos pw
  have le : b+6*σ ≤ w := by unfold b; linarith [show σ ≤ w/12 from min_le_left _ _]
  let D := (|radiusCost M K * C| + 1)*2/(RotationSeries.budget σ)^5
  have pD : 0 < D := by unfold D; positivity
  refine ⟨P,q,X,b,D,h,pb,pD,re,fun z hz => hol z (by linarith),?_⟩
  have small (A B : ℝ) (p : 0 < B) : ∀ᶠ ω : ℝ in 𝓝 Ω, A*|ω-Ω| < B := by
    have f : Continuous (fun ω : ℝ => A*|ω-Ω|) := by fun_prop
    exact f.continuousAt.eventually (gt_mem_nhds (by simp [p]))
  filter_upwards [small C d pd,small D (d/2) (half_pos pd),small D R pr,small D δ pδ,
    small (sixCost M K L J*C) ((RotationSeries.budget σ)^8/2^34) (by positivity)] with ω oc od or' oδ oe
  intro hf
  have x := start ω _ le_rfl
  by_cases eq : ω = Ω
  · subst ω
    refine ⟨X,x.real,x.periods,?_,fun z hz => ⟨x.hol z (by linarith),(hol z (by linarith)).2,by simp⟩⟩
    simpa using x.close_zero pw re
  have po := abs_pos.mpr (sub_ne_zero.mpr eq)
  have first := (x.restrict_width le).weaken (D := d-D*|ω-Ω|) (by linarith)
  have mv : radiusCost M K * (C*|ω-Ω|) ≤ D*|ω-Ω| *(RotationSeries.budget σ)^5/2 := by
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) po.le) ?_
    exact le_of_eq (by unfold D; field_simp)
  obtain ⟨Z,y,near,rot⟩ := solve h.agree hf pg first re
    (fun Y v E pv => uniform Y ω v E pv oc.le) hm (by positivity) ps unit pb
    (by positivity) or'.le oδ.le (by rw [← mul_assoc]; exact oe.le) mv
  exact ⟨Z,y.real,y.periods,near,fun z hz => ⟨y.hol z hz,rot z hz⟩⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
