/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSmooth

/-! # The deuteron, triton and electron moment list at every launch scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

structure Mixture where
  D : Seed
  T : Seed
  E : Seed

namespace Mixture

variable (a : Mixture)

def moments (l : ℝ) : Moments where
  AD := A a.D.law
  AE := A a.E.law
  RD := R a.D.law a.D.mass l
  RT := R a.T.law a.T.mass l
  RE := R a.E.law a.E.mass l
  Q := (R₂ a.D.law a.D.mass l + R₂ a.T.law a.T.mass l)/2 + R₂ a.E.law a.E.mass l
  ad := a.D.A_pos
  ae := a.E.A_pos
  rd := a.D.R_pos l
  rt := a.T.R_pos l
  re := a.E.R_pos l
  quad := add_pos (half_pos (add_pos (a.D.R₂_pos l) (a.T.R₂_pos l))) (a.E.R₂_pos l)

theorem smooth_total : ContDiff ℝ ∞ (fun l => (a.moments l).total) :=
  ((a.D.smooth_R.add a.T.smooth_R).div_const _).add a.E.smooth_R

theorem smooth_det : ContDiff ℝ ∞ (fun l => (a.moments l).determinant) :=
  (contDiff_const.mul a.D.smooth_R).add (contDiff_const.mul a.E.smooth_R)

theorem smooth_quad : ContDiff ℝ ∞ (fun l => (a.moments l).Q) :=
  ((a.D.smooth_R₂.add a.T.smooth_R₂).div_const _).add a.E.smooth_R₂

theorem cold_total :
    (a.moments 0).total =
      (A a.D.law / a.D.mass + A a.T.law / a.T.mass)/2 + A a.E.law / a.E.mass := by
  simp only [Moments.total,moments,a.D.cold,a.T.cold,a.E.cold]

theorem total_bounds :
    ∃ m M : ℝ, 0 < m ∧ ∀ l ∈ Icc (0:ℝ) 1, (a.moments l).total ∈ Icc m M := by
  have s : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨l,_,h⟩ := isCompact_Icc.exists_isMinOn s a.smooth_total.continuous.continuousOn
  obtain ⟨r,_,k⟩ := isCompact_Icc.exists_isMaxOn s a.smooth_total.continuous.continuousOn
  exact ⟨_,_,(a.moments l).total_pos,fun _ e => ⟨h e,k e⟩⟩

theorem quad_bounds :
    ∃ m M : ℝ, 0 < m ∧ ∀ l ∈ Icc (0:ℝ) 1, (a.moments l).Q ∈ Icc m M := by
  have s : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨l,_,h⟩ := isCompact_Icc.exists_isMinOn s a.smooth_quad.continuous.continuousOn
  obtain ⟨r,_,k⟩ := isCompact_Icc.exists_isMaxOn s a.smooth_quad.continuous.continuousOn
  exact ⟨_,_,(a.moments l).quad,fun _ e => ⟨h e,k e⟩⟩

end Mixture

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
