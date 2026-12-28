/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyStrong

/-! # Forward and dual transport limits on the same observation window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {A L R ρ C : ℝ} {D : Set Space} {φ χ : Weight}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Fin 6 → Spacetime → Space → ℝ} {U : Spacetime → Values}

variable {δ : ℕ → ℝ} {V : ℕ → Spacetime → Values}

def generator (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (U : Spacetime → Values) (χ : Weight) (i : Fin 6) (y : XP) :=
  drift m q χ i U y - test (lapWeight rate χ) i y

def adjointLimit (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (U : Spacetime → Values) (φ : Weight) (i : Fin 6) (y : XP) :=
  drift m q φ i U y + test (lapWeight rate φ) i y

structure Dynamics (A : ℝ) (D : Set Space) (R : ℝ) (m : Fin 6 → ℝ)
    (rate : Fin 6 → ℝ → ℝ) (δ : ℕ → ℝ)
    (V : ℕ → Spacetime → Values) (U : Spacetime → Values) : Prop where
  compact : IsCompact D
  mass : ∀ i, 0 < m i
  singular : Sample.Singular R rate
  meas : ∀ i, Measurable (rate i)
  positive : ∀ n, 0 < δ n
  small : Tendsto δ atTop (𝓝[>] 0)
  finite : ∀ n, IntegrableOn (V n) (sectionSet A D)
  target : IntegrableOn U (sectionSet A D)
  conv : Tendsto (fun n => ∫ x in sectionSet A D, ‖V n x - U x‖) atTop (𝓝 0)

variable (w : Dynamics A D R m rate δ V U)
include w

theorem Dynamics.operators (q : Fin 6 → ℝ)
    (c : ∀ i, ContDiff ℝ 2 (φ i)) (p : ∀ i, HasCompactSupport (φ i)) (i : Fin 6) :
    let μ := sectionMeasure A D (closedBall 0 R)
    Strong μ (fun n => forward m q rate (δ n) (V n) φ i) (generator m q rate U φ i) ∧
    Strong μ (fun n => adjoint m q rate (δ n) (V n) φ i) (adjointLimit m q rate U φ i) := by
  intro μ
  let : IsFiniteMeasure (volume.restrict (sectionSet A D)) := section_finite A w.compact
  obtain ⟨K,k,h⟩ := section_box A w.compact
  have a : ∀ᵐ x ∂volume.restrict (sectionSet A D), x ∈ K :=
    (ae_restrict_mem (section_meas A w.compact.measurableSet)).mono fun _ l => h l
  have l : Strong μ (fun n => drift m q φ i (V n)) (drift m q φ i U) :=
    ⟨fun n => drift_int w.mass q c p i (w.finite n),
      drift_int w.mass q c p i w.target,
      drift_strong w.mass q c p i w.finite w.target w.conv R⟩
  obtain ⟨f,e,s⟩ := jump_strong c p k a w.singular w.meas w.positive w.small i
  have b : Strong μ (fun n => test (jumpWeight rate (δ n) φ) i) (test (lapWeight rate φ) i) :=
    ⟨f,e,s⟩
  exact ⟨l.sub b,l.add b⟩

theorem Dynamics.angular_bound (b : Local A D R φ) (i : Fin 6) :
    ∃ B, ∀ᵐ y ∂sectionMeasure A D (closedBall 0 R), ‖test (lapWeight rate φ) i y‖ ≤ B := by
  obtain ⟨K,k,h⟩ := section_box A w.compact
  obtain ⟨M,_,hm⟩ := w.singular i
  obtain ⟨N,pn,u⟩ := Sample.param_op (Sample.slice_smooth b.smooth i) k R
  obtain ⟨ρ,pρ,o⟩ := b.hole
  refine ⟨N*|M| / ρ^2,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (section_meas A b.closed.measurableSet)),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_closedBall (x:=(0:Space)) (ε:=R))),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_ae (show ∀ᵐ v : Space, v ≠ 0 by simp [ae_iff]))] with y a j z
  have v := mem_closedBall_zero_iff.mp j
  obtain ⟨r,d⟩ := hm _ (mem_ball_zero_iff.mpr (by linarith)) z
  have q := norm_pos_iff.mpr z
  have l : Tendsto (fun n => test (jumpWeight rate (δ n) φ) i y) atTop
      (𝓝 (test (lapWeight rate φ) i y)) :=
    (AngleTest.pointwise (Sample.cslot (Sample.slice_smooth b.smooth i) y.1) y.2 r).comp w.small
  apply le_of_tendsto' l.norm
  intro n
  by_cases e : ‖y.2‖ < ρ
  · rw [test, jump_zero _ _ _ _ _ _ (fun p hp => o i (y.1.fst,y.1.snd,p) (hp.trans_lt e)),
      norm_zero]
    positivity
  rw [Real.norm_eq_abs]
  refine (u _ (h a) _ v _ _ r (w.positive n)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d pn) q.le).trans ?_
  calc
    _ = N*M / ‖y.2‖^2 := by field_simp
    _ ≤ N*|M| / ‖y.2‖^2 := by gcongr; exact le_abs_self _
    _ ≤ _ := by have := le_of_not_gt e; gcongr

theorem Dynamics.dual_bound (b : Local A D R φ) (i : Fin 6) (q : Fin 6 → ℝ)
    (a : ∀ᵐ x ∂volume.restrict (sectionSet A D), ‖U x‖ ≤ C) :
    ∃ B, ∀ᵐ y ∂sectionMeasure A D (closedBall 0 R), ‖adjointLimit m q rate U φ i y‖ ≤ B := by
  obtain ⟨M,t⟩ := w.angular_bound b i
  obtain ⟨N,h⟩ := streaming_growth w.mass q b.toProbe.first b.compact
  refine ⟨|N| * (1+C)+M,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,t] with y e l
  refine (norm_add_le _ _).trans (add_le_add ((h _).size _ _ _ |>.trans ?_) l)
  exact (mul_le_mul_of_nonneg_right (le_abs_self N) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (abs_nonneg _))

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
