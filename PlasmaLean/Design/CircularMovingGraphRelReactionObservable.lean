/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionPoint

/-! # Order and Lipschitz control of unactivated reaction observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} {P : Parameters} {W V : Space × Space → ℝ} {B C : ℝ}

/-- A measurable nonnegative test with a prescribed ceiling on the active window. -/
structure Observable (P : Parameters) (W : Space × Space → ℝ) (B : ℝ) : Prop where
  meas : Measurable W
  nonneg : 0 ≤ B
  range : ∀ z, accepted P.c z ≠ 0 → W z ∈ Icc 0 B

/-- Absolute test bound wherever the channel can contribute. -/
theorem Observable.bound (a : Observable P W B) (z : Space × Space) (e : accepted P.c z ≠ 0) :
    ‖W z‖ ≤ B :=
  (Real.norm_of_nonneg (a.range z e).1).le.trans (a.range z e).2

/-- Joint integrability of the pair test against the fuel densities. -/
theorem Observable.integrable (a : Observable P W B) (u : Fiber p) :
    Integrable (pairDensity (scaledRate P.c P.q * W) (feed P u 0) (feed P u 1))
      (cap.prod cap) :=
  (score_kernel P a.meas a.nonneg a.bound).integrable
    (feed_weight P u 0).finite (feed_weight P u 1).finite

/-- A quantitative norm estimate suitable for local scalar feedback. -/
theorem Observable.lip [Fact (1 ≤ p)] (a : Observable P W B) (hp : p = 1 ∨ p = 2) :
    LipschitzWith (P.momentLip p B) (score P W (p := p)) :=
  score_lip P hp a.meas a.nonneg a.bound

/-- Inequalities on accepted inputs pass directly to weighted event integrals,
with arbitrary constant factors on either side. -/
theorem Observable.compare (a : Observable P W B) (b : Observable P V C)
    (u : Fiber p) {α β : ℝ} (h : ∀ z, accepted P.c z ≠ 0 → α * W z ≤ β * V z) :
    α * score P W u ≤ β * score P V u := by
  rw [score,score,count,count,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((a.integrable u).const_mul α) ((b.integrable u).const_mul β) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (feed_box P u 0),
    Measure.quasiMeasurePreserving_snd.ae (feed_box P u 1)] with z f g
  by_cases e : accepted P.c z = 0
  · simp [pairDensity,scaledRate,e]
  have n : 0 ≤ scaledRate P.c P.q z := mul_nonneg P.hq (accepted_range P.hc z).1
  have x := mul_le_mul_of_nonneg_right (h z e) (mul_nonneg n (mul_nonneg f.1 g.1))
  simp only [pairDensity,Pi.mul_apply]
  convert x using 1 <;> ring

/-- The unit test gives the event count in the same notation. -/
theorem observable_one (P : Parameters) : Observable P 1 1 :=
  ⟨measurable_const,zero_le_one,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

/-- Evaluation of the unit test. -/
theorem score_one (P : Parameters) (u : Fiber p) : score P 1 u = events P u := by
  rw [score,mul_one,events]

/-- Lower and upper scalar bounds relative to the true local event rate. -/
theorem Observable.interval (a : Observable P W B) (u : Fiber p)
    {L : ℝ} (l : ∀ z, accepted P.c z ≠ 0 → L ≤ W z) :
    score P W u ∈ Icc (L * events P u) (B * events P u) := by
  have h := (observable_one P).compare a u (α := L) (β := 1)
    (fun z e => by simpa only [Pi.one_apply,mul_one,one_mul] using l z e)
  have k := a.compare (observable_one P) u (α := 1) (β := B)
    (fun z e => by simpa only [Pi.one_apply,mul_one,one_mul] using (a.range z e).2)
  rw [score_one,one_mul] at h k
  exact ⟨h,k⟩

/-- Absolute bounds independent of the current spatial phase and outer
electron momentum window, using only the fixed fuel and reaction data. -/
theorem Observable.cap (a : Observable P W B) (u : Fiber p) :
    score P W u ∈ Icc 0 (B * P.rate) := by
  obtain ⟨i,j⟩ := a.interval u (L := 0) (fun z e => (a.range z e).1)
  rw [zero_mul] at i
  exact ⟨i,j.trans (mul_le_mul_of_nonneg_left (events_bound P u).2 a.nonneg)⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
