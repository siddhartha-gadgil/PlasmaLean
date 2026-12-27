/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildBox

/-! # Nonexpansive truncation of phase densities at a moving ceiling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open scoped ENNReal

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {r : ℝ≥0∞}
  {u v : Lp ℝ r μ} {M N c : ℝ}

def bound (M x : ℝ) := max (min x M) 0

theorem bound_lip (M : ℝ) : LipschitzWith 1 (bound M) :=
  (LipschitzWith.id.min_const M).max_const 0

theorem bound_zero (M : ℝ) : bound M 0 = 0 :=
  max_eq_right (min_le_left _ _)

def clip (M : ℝ) (u : Lp ℝ r μ) := (bound_lip M).compLp (bound_zero M) u

theorem clip_ae (M : ℝ) (u : Lp ℝ r μ) : ⇑(clip M u) =ᵐ[μ] bound M ∘ u :=
  (bound_lip M).coeFn_compLp (bound_zero M) u

theorem clip_box (d : 0 ≤ M) (u : Lp ℝ r μ) : Box M (clip M u) := by
  filter_upwards [clip_ae M u] with z e
  rw [e,Function.comp_apply,bound]
  exact ⟨le_max_right _ _,max_le (min_le_right _ _) d⟩

theorem Box.fix (d : Box M u) : clip M u = u := by
  apply Lp.ext
  filter_upwards [clip_ae M u,d] with z e h
  rw [e,Function.comp_apply,bound,min_eq_left h.2,max_eq_left h.1]

theorem clip_scale (d : 0 < M) (u : Lp ℝ r μ) :
    clip M u = M • clip 1 (M⁻¹ • u) := by
  apply Lp.ext
  filter_upwards [clip_ae M u,clip_ae 1 (M⁻¹ • u),Lp.coeFn_smul (M⁻¹) u,
    Lp.coeFn_smul M (clip 1 (M⁻¹ • u))] with z a b c h
  rw [a,h,Pi.smul_apply,b,Function.comp_apply,Function.comp_apply,c,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,bound,bound,mul_max_of_nonneg _ _ d.le,
    mul_min_of_nonneg _ _ d.le,mul_inv_cancel_left₀ d.ne',mul_one,mul_zero]

variable [Fact (1 ≤ r)]

theorem clip_lip (M : ℝ) : LipschitzWith 1 (clip (μ := μ) (r := r) M) :=
  (bound_lip M).lipschitzWith_compLp (bound_zero M)

theorem clip_cont {Y : Type*} [TopologicalSpace Y] {f : Y → Lp ℝ r μ} {g : Y → ℝ}
    (a : Continuous f) (b : Continuous g) (h : ∀ y, 0 < g y) :
    Continuous (fun y => clip (g y) (f y)) := by
  simp_rw [fun y => clip_scale (h y) (f y)]
  exact b.smul ((clip_lip 1).continuous.comp ((b.inv₀ (fun y => (h y).ne')).smul a))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
