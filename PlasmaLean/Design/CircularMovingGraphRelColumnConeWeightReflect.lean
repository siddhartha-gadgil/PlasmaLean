/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeWeightBase

/-! # Finite speed weights supported on contracting spacetime cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


open Real
variable {T r α : ℝ} {c : Space} {ψ : ℝ × Space → ℝ}

def past (ψ : ℝ × Space → ℝ) (z : ℝ × Space) :=
  3 * ψ (-z.1,z.2) - 2 * ψ (-2*z.1,z.2)

def reflectTime (ψ : ℝ × Space → ℝ) (z : ℝ × Space) :=
  if 0 ≤ z.1 then ψ z else past ψ z

theorem past_zero (ψ : ℝ × Space → ℝ) (x : Space) :
    past ψ (0,x) = ψ (0,x) := by simp [past]; ring

theorem past_smooth (c : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (past ψ) :=
  (contDiff_const.mul (c.comp (contDiff_fst.neg.prodMk contDiff_snd))).sub
    (contDiff_const.mul (c.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)))

theorem past_deriv (c : ContDiff ℝ 1 ψ) (x : Space) :
    fderiv ℝ (past ψ) (0,x) = fderiv ℝ ψ (0,x) := by
  let A := ContinuousLinearMap.fst ℝ ℝ Space
  let B := ContinuousLinearMap.snd ℝ ℝ Space
  have e (a : ℝ) := ((c.differentiable one_ne_zero (a * (0:ℝ),x)).hasFDerivAt.comp
    ((0,x):ℝ × Space) (((a • A).prod B).hasFDerivAt))
  have g := ((e (-1)).const_mul 3).sub ((e (-2)).const_mul 2)
  have h : past ψ = fun z : ℝ × Space =>
      3 * (ψ ∘ ((-1:ℝ) • A).prod B) z - 2 * (ψ ∘ ((-2:ℝ) • A).prod B) z := by
    ext z
    simp [past,A,B]
  rw [h]
  erw [g.fderiv]
  apply ContinuousLinearMap.ext
  intro z
  simp only [mul_zero]
  change (3:ℝ) • fderiv ℝ ψ (0,x) (-1*z.1,z.2) - (2:ℝ) • fderiv ℝ ψ (0,x) (-2*z.1,z.2) = _
  rw [← map_smul,← map_smul,← map_sub]
  congr 1
  ext <;> simp <;> ring

theorem reflect_smooth (c : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (reflectTime ψ) := by
  have g := past_smooth c
  have e (z : ℝ × Space) : HasFDerivAt (reflectTime ψ)
      (if 0 ≤ z.1 then fderiv ℝ ψ z else fderiv ℝ (past ψ) z) z := by
    rcases lt_trichotomy 0 z.1 with p|p|p
    · rw [ite_eq_left p.le]
      apply (c.differentiable one_ne_zero z).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds p)] with v hv
      exact ite_eq_left (le_of_lt hv)
    · obtain ⟨t,x⟩ := z
      change 0 = t at p
      subst t
      rw [ite_eq_left le_rfl]
      have a : HasFDerivWithinAt (reflectTime ψ) (fderiv ℝ ψ (0,x))
          {z | 0 ≤ z.1} (0,x) :=
        (c.differentiable one_ne_zero _).hasFDerivAt.hasFDerivWithinAt.congr
          (fun z hz => ite_eq_left hz) (ite_eq_left le_rfl)
      have b : HasFDerivWithinAt (reflectTime ψ) (fderiv ℝ ψ (0,x))
          {z | z.1 < 0} (0,x) := by
        rw [← past_deriv c]
        apply (g.differentiable one_ne_zero _).hasFDerivAt.hasFDerivWithinAt.congr
          (fun z hz => ite_eq_right (not_le.mpr hz))
        exact (ite_eq_left (le_refl (0:ℝ))).trans (past_zero ψ x).symm
      have h := a.union b
      rwa [show {z : ℝ × Space | 0 ≤ z.1} ∪ {z | z.1 < 0} = univ by
        ext z; simp [le_or_gt],hasFDerivWithinAt_univ] at h
    rw [ite_eq_right (not_le.mpr p)]
    apply (g.differentiable one_ne_zero z).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds p)] with v hv
    exact ite_eq_right (not_le.mpr hv)
  refine contDiff_one_iff_fderiv.mpr ⟨fun z => (e z).differentiableAt,?_⟩
  rw [show fderiv ℝ (reflectTime ψ) = _ from funext fun z => (e z).fderiv]
  refine continuous_if_le continuous_const continuous_fst
    (c.continuous_fderiv (by simp)).continuousOn (g.continuous_fderiv (by simp)).continuousOn ?_
  rintro ⟨t,x⟩ h
  change 0 = t at h
  subst t
  exact (past_deriv c x).symm
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
