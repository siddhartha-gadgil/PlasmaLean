/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorHit
public import PlasmaLean.Design.CircularSixUniform

/-! # Newton iteration with common intersection bounds for varying return maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace RotationSeries
open Persist.InteriorSeed

private theorem correction_trace_fixed {T : Plane → Plane} {H I : ℝ → ℝ} {δ L : ℝ}
    (trace : HitBound T H I δ L) :
    ∀ P : Angles → Angles,
      (∀ q, P (embedPoint q) = embedPoint (T q)) →
      ∀ {X Y q Ω b σ M K γ e J d}, Correction P X Y q Ω b σ M K γ e J L →
        2*σ < b → CloseGraph Y H I d → d ≤ δ → GraphTrace P Y Ω L := by
  intro P agree X Y q Ω b σ M K γ e J d corr lt near small
  have diff : DifferentiableOn ℂ Y {z : ℂ | |z.im| < b-2*σ} :=
    fun z hz => (corr.hol z hz).differentiableWithinAt
  have an (t : ℝ) : AnalyticAt ℂ Y t := diff.analyticAt
    ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp; linarith))
  exact trace P Y agree an corr.real corr.periods.curve
    ⟨fun t => (near.1 t).trans small,fun t => (near.2 t).trans small⟩ Ω


private theorem step_six_fixed {T : Plane → Plane} {H I : ℝ → ℝ}
    {δ L : ℝ} (hit : HitBound T H I δ L) (pl : 0 ≤ L) :
    ∀ {P : Angles → Angles} {q : Angles → ℂ}
      {X : ℂ → Angles} {Ω γ M K J R b d a e σ : ℝ},
      (∀ x, P (embedPoint x) = embedPoint (T x)) →
      Ω/(2*π) ∈ CoilControl.retained γ 6 → 0 < γ →
      Trial P X q H I Ω γ M b d e → CloseGraph X H I a →
      StepData P X q Ω b M K γ e J R → Reality P X q →
      0 ≤ e → 0 < σ → σ ≤ 1 → 3*σ < b →
      stepRadius M K e (budget σ) ≤ R → a + shiftCost M K e σ ≤ δ →
      ∃ Y : ℂ → Angles,
        Trial P Y q H I Ω γ M (b-3*σ) (d + shiftCost M K e σ)
          (sixCost M K L J * e^2 / (budget σ)^8) ∧
        CloseGraph Y H I (a + shiftCost M K e σ) ∧
        ∀ z : ℂ, |z.im| < b-3*σ → ‖Y z - X z‖ ≤ stepRadius M K e (budget σ) := by
  have tr := correction_trace_fixed hit
  intro P q X Ω γ M K J R b d a e σ agree hf pg x near h real pe p u lt fits small
  obtain ⟨pd,ds,_⟩ := budget_bounds p u
  have du := ds.trans u
  obtain ⟨Y,c⟩ := h.advance_six pg (lower_six hf pg) real pe pl p u (by linarith) fits
  have hx : ∀ z : ℂ, |z.im| < b-2*σ+2*budget σ → DifferentiableAt ℂ X z :=
    fun z hz => x.hol z (by linarith)
  have close := c.close hx pd du (by linarith) near
  have trace := tr P agree c (by linarith) close small
  refine ⟨Y,⟨fun z hz => c.hol z (by linarith),c.real,c.periods,?_,?_,?_⟩,close,
    fun z hz => c.move z (by linarith)⟩
  · intro z hz
    have mv := c.move z (by linarith)
    have bd := mv.trans ((le_div_iff₀ pd).mpr
      (mul_le_of_le_one_right ((norm_nonneg _).trans mv) du))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X z) _).trans
      ((add_le_add bd (x.close z (by linarith))).trans_eq (add_comm _ _))
  · intro z hz
    have bd := c.slope hx pd (z := z) (by linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv X z) _).trans
      ((add_le_add bd (x.slope z (by linarith))).trans_eq (add_comm _ _))
  · intro z hz
    refine (c.defect trace z (by linarith)).trans_eq ?_
    have pm := zero_lt_one.trans_le h.one
    unfold sixCost
    field_simp


private theorem run_six_restart_fixed {T : Plane → Plane} {H I : ℝ → ℝ}
    {δ L : ℝ} (hit : HitBound T H I δ L) (pl : 0 ≤ L) :
    ∀ {P : Angles → Angles} {q : Angles → ℂ}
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
    obtain ⟨Y,y,cl,m⟩ := step_six_fixed hit pl agree hf pg x.property.1 x.property.2 data re pn p u lt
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

private theorem solve_six_restart_fixed {T : Plane → Plane} {H I : ℝ → ℝ}
    {δ L : ℝ} (hit : HitBound T H I δ L) (pl : 0 ≤ L) :
    ∀ {P : Angles → Angles} {q : Angles → ℂ}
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
  intro P q X Ω γ M K J R b d a e σ α agree hf pg start re uniform hm pe ps unit pb pa ar ad err mv
  obtain ⟨Y,init,T,near,steps⟩ := run_six_restart_fixed hit pl agree hf pg start re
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

theorem solve_six_uniform_fixed {T : Plane → Plane} {H I : ℝ → ℝ}
    {δ L : ℝ} (hit : HitBound T H I δ L) (pl : 0 ≤ L) :
    ∀ {P : Angles → Angles} {q : Angles → ℂ}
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
  intro P q X Ω γ M K J R b d a e σ agree hf pg start re uniform hm pe ps unit pb pa ar ad err mv
  simpa only [zero_add] using solve_six_restart_fixed hit pl agree hf pg start (start.close_zero (by positivity) re)
    uniform hm pe ps unit pb pa ar (by simpa only [zero_add] using ad) err mv



end RotationSeries
end PlasmaLean.Circular.Construction.Flow
