/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeChainTest

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

variable {T x κ : ℝ} {f D : ℝ → ℝ}

def extend (T x : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  if s ≤ 0 then x else if s ≤ T then f s else 0

def smooth (T x : ℝ) (f : ℝ → ℝ) (κ t : ℝ) :=
  ∫ s, extend T x f s * atCenter κ (t-κ) s

theorem initial (p : 0 < κ) (T x : ℝ) (f : ℝ → ℝ) : smooth T x f κ 0 = x := by
  have g : (fun s => extend T x f s * atCenter κ (0-κ) s) = fun s => x * bump κ (0-κ-s) := by
    funext s
    by_cases a : s ≤ 0
    · simp [extend,a,atCenter]
    simp only [atCenter,mul_zero,bump_off p (show κ ≤ ‖0-κ-s‖ by
      rw [Real.norm_eq_abs]; linarith [neg_le_abs (0-κ-s)])]
  unfold smooth
  rw [g,integral_const_mul,integral_sub_left_eq_self,bump_integral p,mul_one]

theorem extend_eq (T x : ℝ) (f : ℝ → ℝ) :
    extend T x f = (Iic 0).indicator (fun _ => x) + (Ioc 0 T).indicator f := by
  ext s
  by_cases a : s ≤ 0
  · simp [extend,a,indicator,not_lt.mpr a]
  simp [extend,a,indicator,lt_of_not_ge a]

theorem extend_zero (T : ℝ) (f : ℝ → ℝ) : extend T 0 f = (Ioc 0 T).indicator f := by
  rw [extend_eq]
  ext s
  simp [indicator]

theorem input (j : Trace T x f D) : IntegrableOn f (Ioc 0 T) := by
  obtain ⟨_,b⟩ := j.lipschitz
  exact ((b.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self).congr j.path.symm

theorem extend_local (i : IntegrableOn f (Ioc 0 T)) (x : ℝ) :
    LocallyIntegrable (extend T x f) volume := by
  rw [extend_eq]
  exact ((locallyIntegrable_const x).indicator measurableSet_Iic).add
    (i.integrable_indicator measurableSet_Ioc).locallyIntegrable

theorem regular (i : IntegrableOn f (Ioc 0 T)) (p : 0 < κ) (x : ℝ) :
    ContDiff ℝ ∞ (smooth T x f κ) :=
  ((bump_compact p).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (extend_local i x) (bump_smooth κ)).comp (contDiff_id.sub contDiff_const)

theorem deriv_smooth (i : IntegrableOn f (Ioc 0 T)) (p : 0 < κ) (x t : ℝ) :
    deriv (smooth T x f κ) t = ∫ s, extend T x f s * deriv (bump κ) (t-κ-s) := by
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have j := (bump_compact p).hasFDerivAt_convolution_right A (extend_local i x)
    ((bump_smooth κ).of_le (by simp)) (t-κ)
  have d := j.comp_hasDerivAt t ((hasDerivAt_id' t).sub_const κ)
  change deriv ((extend T x f ⋆[A,volume] bump κ) ∘ (fun y => y-κ)) t = _
  rw [d.deriv,convolution_precompR_apply A (extend_local i x)
    ((bump_compact p).fderiv ℝ) ((bump_smooth κ).continuous_fderiv (by simp))]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
