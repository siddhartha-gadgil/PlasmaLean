/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProductWeak
public import PlasmaLean.Design.CircularMovingGraphRelProductBirth


/-! # Emission from the actual isotropic product space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

abbrev Draw := (Space × Space) × Direction

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ} {ht : θ ∈ Icc (15:ℝ) 15.01}

def trials (ht : θ ∈ Icc (15:ℝ) 15.01) : Measure Draw :=
  ((law ht).prod (law ht)).prod isotropic

instance : IsProbabilityMeasure (trials ht) := by unfold trials; infer_instance

/-- Extend rates by endpoint values to handle time derivatives. -/
def watch (r : ℝ) := min 10 (max 0 r)

theorem watch_mem (r : ℝ) : watch r ∈ Icc (0:ℝ) 10 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem watch_eq (h : t ∈ Icc (0:ℝ) 10) : watch t = t := by
  rw [watch,max_eq_right h.1,min_eq_right h.2]

def birthWeight (c θ q : ℝ) (u v : ℝ → Space → ℝ) (r : ℝ) (z : Draw) :=
  q/4 * events (kernel c θ) u v (watch r) z.1

variable (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
include d

theorem event_source {out : Draw → Space} (m : Measurable out) :
    Emitter.Source out (birthWeight c θ q u v) := by
  refine ⟨m,fun r => ?_,fun z => ?_,fun r z => ?_⟩
  · exact measurable_const.mul (((d.kernel.mul
      ((d.du _ (watch_mem r)).1.comp measurable_fst)).mul
      ((d.dv _ (watch_mem r)).1.comp measurable_snd)).comp measurable_fst)
  · have a : ContinuousOn (fun s => u s z.1.1) (Icc (0:ℝ) 10) := fun t h =>
      (d.loss₁ t h _).continuousAt.continuousWithinAt
    have b : ContinuousOn (fun s => v s z.1.2) (Icc (0:ℝ) 10) := fun t h =>
      (d.loss₂ t h _).continuousAt.continuousWithinAt
    have w : Continuous watch := by unfold watch; fun_prop
    exact continuous_const.mul ((continuous_const.mul
      (a.comp_continuous w watch_mem)).mul (b.comp_continuous w watch_mem))
  · have p := (event_data d (watch_mem r)).2 z.1
    have e : events (kernel c θ) u v (watch r) z.1 ≤ 16.9 :=
      (mul_le_of_le_one_right (mul_nonneg (d.range _).1 ((d.du _ (watch_mem r)).2 _))
        (d.flip.upper (watch_mem r) _)).trans
        ((mul_le_of_le_one_right (d.range _).1 (d.upper (watch_mem r) _)).trans (d.range _).2)
    exact ⟨mul_nonneg (by linarith [d.scale.1]) p,
      (mul_le_mul (by linarith [d.scale.2] : q/4 ≤ 0.01/4) e p
        (by norm_num)).trans (by norm_num)⟩

variable {out : Draw → Space} {φ : Space → ℝ} {B : ℝ}

def emits (ht : θ ∈ Icc (15:ℝ) 15.01) (c q : ℝ) (u v : ℝ → Space → ℝ)
    (out : Draw → Space) (r : ℝ) :=
  Emitter.cloud (trials ht) out (birthWeight c θ q u v r)

def population (ht : θ ∈ Icc (15:ℝ) 15.01) (c q : ℝ) (u v : ℝ → Space → ℝ)
    (out : Draw → Space) (a : ℝ) :=
  Emitter.store (trials ht) out (birthWeight c θ q u v) a

theorem populations :
    Emitter.Weak 3 (emits ht c q u v (Function.uncurry (outAlpha θ)))
      (population ht c q u v (Function.uncurry (outAlpha θ)) 3) ∧
    Emitter.Weak 0 (emits ht c q u v (Function.uncurry (outNeutron θ)))
      (population ht c q u v (Function.uncurry (outNeutron θ)) 0) :=
  ⟨(event_source d (outAlpha_measurable _)).evolves (by norm_num),
    (event_source d (outNeutron_measurable _)).evolves le_rfl⟩


theorem emission (mo : Measurable out) (mf : Measurable φ) (pb : 0 ≤ B)
    (b : ∀ z : Draw, kernel c θ z.1 ≠ 0 → ‖φ (out z)‖ ≤ B)
    {P : Space × Space → ℝ} (p : ∀ x, kernel c θ x ≠ 0 →
      (∫ y, φ (out (x,y)) ∂isotropic) = P x) (h : t ∈ Icc (0:ℝ) 10) :
    (∫ x, φ x ∂emits ht c q u v out t) =
      spent (law ht) (law ht) q (kernel c θ) u v P t := by
  have s := event_source d mo
  have w : Emitter.ActiveBound out (birthWeight c θ q u v) φ B :=
    fun _ z nz => b z (fun k => nz (by simp [birthWeight,events,k]))
  have i : Integrable (fun z => φ (out z)*birthWeight c θ q u v t z) (trials ht) :=
    Integrable.of_bound ((mf.comp mo).mul (s.meas _)).aestronglyMeasurable B
      (ae_of_all _ (w.mul pb s t))
  rw [emits,Emitter.cloud_test mo (s.meas t) (ae_of_all _ fun z => (s.capped t z).1) mf]
  unfold trials at i ⊢
  rw [integral_prod _ i,spent,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [birthWeight]
  rw [integral_mul_const,watch_eq h]
  by_cases k : kernel c θ x = 0
  · simp [events,k]
  rw [p x k]
  unfold events
  ring

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
