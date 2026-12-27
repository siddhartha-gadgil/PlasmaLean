/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundPair
public import PlasmaLean.Design.CircularMovingNewtonMass
public import PlasmaLean.Design.CircularMovingWeakCross
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Newtonian Fields.QSRank Vacuum SmoothBoundary Metric
open scoped RealInnerProductSpace

variable {ψ : Space → ℝ} {κ : ℝ} {J : Space → Space}
    (b : BoundedWinding κ J) (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)

theorem solenoidal (h : BoundedWinding κ J) : Stress.WeakSolenoidal univ (volumeField κ J) := by
  intro ψ c k _
  obtain ⟨r,d⟩ := raw_pair (c.continuous_fderiv one_ne_zero) (k.fderiv ℝ) h
  refine ⟨r,?_⟩
  rw [d]
  simp_rw [angular_test c k]
  simp

def firstTerm (ψ : Space → ℝ) (J : Space → Space) (e : Space) (x y : Space) :=
  fderiv ℝ ψ x (⟪e,inverseCube (x-y)⟫ • J y)

def secondTerm (ψ : Space → ℝ) (J : Space → Space) (e : Space) (x y : Space) :=
  fderiv ℝ ψ x (⟪e,J y⟫ • inverseCube (x-y))

include b c k

theorem both_int (e : Space) :
    Integrable (Function.uncurry (firstTerm ψ J e)) (volume.prod volume) ∧
    Integrable (Function.uncurry (secondTerm ψ J e)) (volume.prod volume) := by
  let A := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space) (innerSL ℝ e))
  have i := pair_int (c.continuous_fderiv one_ne_zero) (k.fderiv ℝ) b.integrable
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space) (innerSL ℝ e))
  exact ⟨i,pair_int (c.continuous_fderiv one_ne_zero) (k.fderiv ℝ) b.integrable A.flip⟩

theorem first_zero (e : Space) : (∫ y, ∫ x, firstTerm ψ J e x y) = 0 := by
  have i := (both_int b c k e).1
  let q := fun y z => firstTerm ψ J e (y+z) y
  have iq : Integrable (Function.uncurry q) (volume.prod volume) :=
    ((measurePreserving_prod_add volume volume).integrable_comp_of_integrable i.swap)
  have eq (y : Space) : (∫ x, firstTerm ψ J e x y) = ∫ z, q y z :=
    (integral_add_left_eq_self (fun x => firstTerm ψ J e x y) y).symm
  simp_rw [eq]
  rw [integral_integral_swap iq]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  let f := fun y => ψ (y+z)
  have cf : ContDiff ℝ 1 f := c.comp (contDiff_id.add contDiff_const)
  have a (y : Space) : q y z = ⟪e,inverseCube z⟫ * fderiv ℝ f y (J y) := by
    have d : HasFDerivAt f (fderiv ℝ ψ (y+z)) y := by
      exact ((c.differentiable one_ne_zero (y+z)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).add_const z))
    unfold q firstTerm
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,d.fderiv]
  simp_rw [a]
  rw [integral_const_mul,b.weak _ cf,mul_zero]
  rfl

omit b in
theorem second_mass (e : Space) :
    (∫ y, ∫ x, secondTerm ψ J e x y) =
      -(4*Real.pi) * ∫ y, ψ y * ⟪e,J y⟫ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [secondTerm,map_smul,smul_eq_mul,integral_const_mul,radial_test c k]
  ring

omit b c k in
private theorem triple (a j v : Space) :
    cross a (cross j v) = ⟪a,v⟫ • j - ⟪a,j⟫ • v := by
  ext i
  fin_cases i <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

/-- Distributional Ampère law tested by a compact scalar times any constant vector. -/
theorem ampere (e : Space) :
    Integrable (fun x => fderiv ℝ ψ x (cross e (volumeField κ J x))) ∧
    (∫ x, fderiv ℝ ψ x (cross e (volumeField κ J x))) = κ * ∫ y, ψ y * ⟪e,J y⟫ := by
  let A := fun x => (fderiv ℝ ψ x).comp (crossBilinear e)
  have ca : Continuous A := (c.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have ka : HasCompactSupport A := by
    apply HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ).isCompact
    intro x hx
    by_contra h
    exact hx (by simp [A,image_eq_zero_of_notMem_tsupport h])
  obtain ⟨i,w⟩ := raw_pair ca ka b
  obtain ⟨f,g⟩ := both_int b c k e
  refine ⟨i,w.trans ?_⟩
  have eq : (∫ y, ∫ x, A x (cross (J y) (inverseCube (x-y)))) =
      (∫ y, ∫ x, firstTerm ψ J e x y) - (∫ y, ∫ x, secondTerm ψ J e x y) := by
    erw [← integral_sub f.integral_prod_right g.integral_prod_right]
    apply integral_congr_ae
    filter_upwards [f.prod_left_ae,g.prod_left_ae] with y a d
    erw [← integral_sub a d]
    apply integral_congr_ae
    filter_upwards with x
    simp only [A,ContinuousLinearMap.comp_apply,crossBilinear_apply,triple,map_sub,
      Function.uncurry_apply_pair,firstTerm,secondTerm]
  rw [eq,first_zero b c k,second_mass c k]
  have pi := Real.pi_pos
  field_simp
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
