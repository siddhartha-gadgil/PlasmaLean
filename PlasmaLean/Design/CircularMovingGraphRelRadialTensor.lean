/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialTemperature
public import PlasmaLean.Design.CircularMovingGraphRelProfile

/-! # Isotropic three-dimensional stress from an orthogonally invariant measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Invariance of the physical momentum measure including its abundance. -/
def Spherical (ρ : Measure Space) : Prop :=
  ∀ e : Space ≃ₗᵢ[ℝ] Space, MeasurePreserving e ρ ρ

/-- Full pressure tensor of a single population, evaluated on two test vectors.
The momentum variable has units of keV/c and the velocity is in units of c. -/
def stress (ρ : Measure Space) (m : ℝ) (a b : Space) :=
  ∫ p, ⟪a,p⟫ * ⟪b,Profile.speedVector m p⟫ ∂ρ

/-- The pressure observable, equal to half the trace of the stress. -/
def pressureMoment (ρ : Measure Space) (m : ℝ) :=
  ∫ p, pressureAt m (shellK m p) ∂ρ

variable {ρ : Measure Space} {m cap : ℝ}

/-- Speed and magnitude of a momentum in the physical energy window. -/
theorem shell_bounds (hm : 0 < m) (p : Space) :
    ‖p‖ ≤ m+shellK m p ∧ ‖Profile.speedVector m p‖ ≤ 1 := by
  have h : ‖p‖ ≤ m+shellK m p := by
    rw [shellK,add_sub_cancel]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have d := add_pos_of_pos_of_nonneg hm (shellK_nonneg m p)
  rw [Profile.speedVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),
    inv_mul_le_iff₀ d,mul_one]
  exact ⟨h,h⟩

/-- The physical velocity vector transforms covariantly. -/
theorem speed_rotate (e : Space ≃ₗᵢ[ℝ] Space) (m : ℝ) (p : Space) :
    Profile.speedVector m (e p) = e (Profile.speedVector m p) := by
  simp only [Profile.speedVector,shellK,e.norm_map,map_smul]

/-- Unnormalized physical current vanishes for a finite spherical population.
Its magnitude is integrable independently of the kinetic window. -/
theorem spherical_current [IsFiniteMeasure ρ] (s : Spherical ρ) (hm : 0 < m) :
    Integrable (Profile.speedVector m) ρ ∧ (∫ p, Profile.speedVector m p ∂ρ) = 0 := by
  have h : Measurable (Profile.speedVector m) := by unfold Profile.speedVector shellK; fun_prop
  refine ⟨.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun p => (shell_bounds hm p).2),?_⟩
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have q := (s e).integral_comp e.toHomeomorph.measurableEmbedding (Profile.speedVector m)
  simp only [speed_rotate] at q
  change (∫ p, -Profile.speedVector m p ∂ρ) = _ at q
  rw [integral_neg] at q
  ext i
  have a := congrArg (fun p : Space => p i) q
  simp only [PiLp.neg_apply] at a
  exact neg_eq_self.mp a

/-- Integrability of the actual stress integrand in every pair of directions. -/
theorem stress_int [IsFiniteMeasure ρ] (hm : 0 < m)
    (cut : ∀ᵐ p ∂ρ, shellK m p ≤ cap) (a b : Space) :
    Integrable (fun p => ⟪a,p⟫ * ⟪b,Profile.speedVector m p⟫) ρ := by
  have v : Continuous (Profile.speedVector m) :=
    (Continuous.inv₀ (continuous_const.add (shellK_smooth hm).continuous)
      (fun x => (add_pos_of_pos_of_nonneg hm (shellK_nonneg m x)).ne')).smul continuous_id
  refine .of_bound (by fun_prop) (‖a‖*(m+cap)*‖b‖) ?_
  filter_upwards [cut] with p hp
  obtain ⟨l,u⟩ := shell_bounds hm p
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg ⟪b,Profile.speedVector m p⟫) |>.trans
  · exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm b _).trans (mul_le_of_le_one_right (norm_nonneg _) u))
      (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (l.trans (add_le_add le_rfl hp))))
  · exact (abs_real_inner_le_norm a p).trans
      (mul_le_mul_of_nonneg_left (l.trans (add_le_add le_rfl hp)) (norm_nonneg _))

/-- Simultaneous orthogonal invariance of the two tensor arguments. -/
theorem stress_rotate (s : Spherical ρ) (m : ℝ) (e : Space ≃ₗᵢ[ℝ] Space) (a b : Space) :
    stress ρ m (e a) (e b) = stress ρ m a b := by
  have h := (s e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun p => ⟪e a,p⟫ * ⟪e b,Profile.speedVector m p⟫)
  simp only [speed_rotate,e.inner_map_map] at h
  exact h.symm

/-- Every diagonal value is the squared norm times the value on a unit vector. -/
theorem stress_diagonal (s : Spherical ρ) (m : ℝ) (a : Space) {b : Space} (hb : ‖b‖ = 1) :
    stress ρ m a a = ‖a‖^2 * stress ρ m b b := by
  have r : ‖a‖ = ‖‖a‖ • b‖ := by rw [norm_smul,hb,mul_one,norm_norm]
  have h := stress_rotate s m (ℝ ∙ (a-‖a‖ • b))ᗮ.reflection a a
  rw [Submodule.reflection_sub r] at h
  rw [← h,stress,stress,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [real_inner_smul_left]
  ring

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
