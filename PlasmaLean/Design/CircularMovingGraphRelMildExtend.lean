/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildClip

/-! # An extension of the gain with a moving phase bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open scoped ENNReal

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {r : ℝ≥0∞} [Fact (1 ≤ r)]
  {u v : Lp ℝ r μ} {M N c : ℝ}

variable {T ρ : ℝ} {F : ℝ → Lp ℝ r μ → Lp ℝ r μ} {K : ℝ≥0}

/-- The gain already includes the nonnegative part of a constant loss
shift. The linear growth bound is allowed to be independent of that shift. -/
structure Safe (F : ℝ → Lp ℝ r μ → Lp ℝ r μ) (K : ℝ≥0) (T ρ M N : ℝ) : Prop where
  start : 0 < M
  growth : 0 ≤ N
  loss : 0 ≤ ρ
  joint : ContinuousOn (fun z : ℝ × Lp ℝ r μ => F z.1 z.2)
    {z | z.1 ∈ Icc 0 T ∧ Box (M+z.1*N) z.2}
  lip : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) {u | Box (M+t*N) u}
  gain : ∀ t ∈ Icc 0 T, ∀ u, Box (M+t*N) u → Box (ρ*(M+t*N)+N) (F t u)

variable (p : 0 ≤ T)

def extendGain (p : 0 ≤ T) (M N : ℝ) (F : ℝ → Lp ℝ r μ → Lp ℝ r μ)
    (t : ℝ) (u : Lp ℝ r μ) :=
  let s := (projIcc 0 T p t).val
  F s (clip (M+s*N) u)

omit [Fact (1 ≤ r)] in
theorem extend_eq {t : ℝ} (h : t ∈ Icc 0 T) (M N : ℝ)
    (F : ℝ → Lp ℝ r μ → Lp ℝ r μ) (u : Lp ℝ r μ) :
    extendGain p M N F t u = F t (clip (M+t*N) u) := by
  rw [extendGain,projIcc_of_mem p h]

theorem Safe.pos (a : Safe F K T ρ M N) (t : ℝ) (h : 0 ≤ t) :
    0 < M+t*N := add_pos_of_pos_of_nonneg a.start (mul_nonneg h a.growth)

theorem Safe.extend (a : Safe F K T ρ M N) : Gain (extendGain p M N F) K T := by
  constructor
  · let s := fun z : ℝ × Lp ℝ r μ => (projIcc 0 T p z.1).val
    have d : Continuous s :=
      continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)
    have h := clip_cont (show Continuous (Prod.snd : ℝ × Lp ℝ r μ → Lp ℝ r μ)
      from continuous_snd) (continuous_const.add (d.mul continuous_const))
      (fun z => a.pos (s z) (projIcc 0 T p z.1).property.1)
    exact a.joint.comp_continuous (d.prodMk h) fun z =>
      ⟨(projIcc 0 T p z.1).property,clip_box (a.pos _ (projIcc 0 T p z.1).property.1).le _⟩
  intro t h
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [extend_eq p h,extend_eq p h]
  have e := a.pos t h.1
  refine ((a.lip t h).dist_le_mul _ (clip_box e.le u) _ (clip_box e.le v)).trans ?_
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  simpa only [NNReal.coe_one,one_mul] using (clip_lip (M+t*N)).dist_le_mul u v

theorem Safe.bounded (a : Safe F K T ρ M N) {t : ℝ} (h : t ∈ Icc 0 T)
    (u : Lp ℝ r μ) :
    Box (ρ*(M+t*N)+N) (extendGain p M N F t u) := by
  rw [extend_eq p h]
  exact a.gain t h _ (clip_box (a.pos t h.1).le u)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
