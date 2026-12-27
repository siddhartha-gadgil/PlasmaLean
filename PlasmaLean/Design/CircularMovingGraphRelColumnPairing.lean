/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReadLimit

/-! # The Pulse.Transport.streaming moment of the spatially smoothed equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {D H : ℕ → Field} {X Y : ℝ × Space → Space} {ι : ℕ → ℕ}
    {m q : Fin 6 → ℝ} {φ : Weight}

open Mild.Pulse (stream)

theorem eval_stream (m q : Fin 6 → ℝ) (D H : Field) (φ : Weight)
    (t : ℝ) (x : Space) (y : Species.Momentum) :
    Pulse.eval (stream m q D H φ) t (x,y) =
      streamAt m q φ (Function.uncurry D.val) (Function.uncurry H.val) (t,x) y := by
  have re : readE (Species.electric (D.val t x)) = D.val t x := by
    ext i
    fin_cases i <;> simp [readE, Species.electric]
  have rb : readB (Species.electric (D.val t x)) = 0 := by
    ext i
    fin_cases i <;> simp [readB, Species.electric]
  unfold streamAt Pulse.Transport.streaming
  rw [kick_eq]
  simp only [values,Function.uncurry_apply_pair,re,rb,zero_add]
  rfl

theorem pairing_stream (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (j : Test φ) (h : Windowed φ 0 b)
    (D H : Field) (t : ℝ) (u : Total) :
    Pulse.moment (stream m q D H φ) t u =
      ∫ x in ball (0:Space) b, integralTest
        (streamAt m q φ (Function.uncurry D.val) (Function.uncurry H.val) (t,x))
        (atPoint u x) := by
  have e := Pulse.stream_test m q D H d j.supp pm
  obtain ⟨C,g⟩ := e.bound
  have a : Integrable (fun v => u v * Pulse.eval (stream m q D H φ) t v) Species.ν := by
    refine (L1.integrable_coeFn u).mul_bdd (e.eval_cont t).aestronglyMeasurable
      (ae_of_all _ fun v => ?_) (c := C)
    simpa only [Complex.norm_real] using g t v
  rw [Pulse.moment,integral_prod _ a,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top u] with x hx
  by_cases o : x ∈ ball (0:Space) b
  · rw [indicator_of_mem o]
    apply integral_congr_ae
    filter_upwards [hx] with y r
    exact congrArg₂ (· * ·) r.symm (eval_stream _ _ _ _ _ _ _ _)
  rw [indicator_of_notMem o]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change u (x,y) * Pulse.eval (stream m q D H φ) t (x,y) = 0
  rw [eval_stream,streamAt,Pulse.Transport.streaming,h _ t x _ o]
  simp

theorem read_strip (h : Windowed φ 0 b) (v : ℝ × Space → Cell)
    (a : Integrable (reading m q φ X Y v) (tube A b)) :
    Integrable (reading m q φ X Y v) (strip A) ∧
      (∫ x, reading m q φ X Y v x ∂tube A b) = ∫ x, reading m q φ X Y v x ∂strip A := by
  let K : Set (ℝ × Space) := Prod.snd ⁻¹' ball (0:Space) b
  have e : K.indicator (reading m q φ X Y v) = reading m q φ X Y v := by
    funext x
    by_cases y : x ∈ K
    · exact indicator_of_mem y _
    rw [indicator_of_notMem y]
    simp [reading,integralTest,streamAt,Pulse.Transport.streaming,h _ _ _ _ y]
  have mK : MeasurableSet K := measurableSet_ball.preimage measurable_snd
  rw [tube_restrict] at a ⊢
  exact ⟨e ▸ (integrable_indicator_iff mK).mpr a,
    (integral_indicator mK).symm.trans (congrArg (fun g => ∫ x, g x ∂strip A) e)⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
