/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineScale

/-! # Uniform magnetic estimate on a single ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel
open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical
open MaxwellGroup.Kirchhoff

open scoped ENNReal

variable {B A : Space → Space} {F G : Map3} {J N : Ray → Map3}
    {M P Q S t : ℝ} {a : Space → ℝ≥0∞}

theorem ray_integrable {U : MaxwellGroup.State} (u : ∀ᵐ x, U x = magnetic (B x))
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) (v y : Space) (t : ℝ) :
    Integrable (fun x => ⟪B x,A (x-y) - t • fderiv ℝ A (x-y) v⟫) := by
  let T := fun x => A x - t • fderiv ℝ A x v
  have ct : Continuous T := c.continuous.sub
    (((c.continuous_fderiv one_ne_zero).clm_apply continuous_const).const_smul t)
  have kt : HasCompactSupport T := by
    apply (k.sub ((k.fderiv ℝ).comp_left (g:=fun d : Space →L[ℝ] Space => t • d v)
      (show (fun d : Space →L[ℝ] Space => t • d v) 0 = 0 by simp))).mono
    intro x h e
    exact h e
  have mt : MemLp (fun x => T (x-y)) 2 volume :=
    (ct.memLp_of_hasCompactSupport kt).comp_measurePreserving
      (measurePreserving_sub_right volume y)
  have mb := readB.comp_memLp U
  apply (L2.integrable_inner (𝕜:=ℝ) (mb.toLp _) (mt.toLp _)).congr
  filter_upwards [mb.coeFn_toLp,mt.coeFn_toLp,u] with x b g h
  rw [b,g,Function.comp_apply,h]
  have e (z : Space) : readB (magnetic z) = z := by
    ext i
    fin_cases i <;> simp [readB,magnetic]
  rw [e]

theorem Gradients.ray_bound {U : MaxwellGroup.State} (r : Gradients B F G J N)
    (u : ∀ᵐ x, U x = magnetic (B x)) (b : RegularBound B M)
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (j : ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖J θ q‖ ≤ P)
    (n : ∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖N θ q‖ ≤ Q)
    (m : Measurable a) (d : ∀ x, ‖A x‖ₑ ≤ a x) (w : (∫⁻ x, a x) = 1)
    (ht : t ∈ Icc 0 S) (θ : Ray) (y : Space) :
    ‖∫ x, ⟪B x,A (x-y) - t • fderiv ℝ A (x-y) (θ:Space)⟫‖ₑ ≤
      ENNReal.ofReal (M + S*M) +
      ENNReal.ofReal t * (ENNReal.ofReal Q * probe G a y + ENNReal.ofReal P * probe F a y) := by
  obtain ⟨i,h⟩ := r.shift θ c k y
  rw [← add_sub_cancel_right (∫ x, ⟪B x,A (x-y) - t • fderiv ℝ A (x-y) (θ:Space)⟫)
    (t * (∫ x, ⟪B x,fderiv ℝ A (x-y) (θ:Space)⟫ + ⟪fderiv ℝ B x (θ:Space),A (x-y)⟫))]
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul,← integral_add (ray_integrable u c k θ y t) (i.const_mul t)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have am : (∫⁻ x, a (x-y)) = 1 := ((measurePreserving_sub_right volume y).lintegral_comp m).trans w
    rw [← mul_one (ENNReal.ofReal (M+S*M)),← am,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [b] with x l
    have eq : ⟪B x,A (x-y) - t • fderiv ℝ A (x-y) (θ:Space)⟫ +
          t * (⟪B x,fderiv ℝ A (x-y) (θ:Space)⟫ + ⟪fderiv ℝ B x (θ:Space),A (x-y)⟫) =
        ⟪B x + t • fderiv ℝ B x (θ:Space),A (x-y)⟫ := by
      rw [inner_sub_right,real_inner_smul_right,inner_add_left,real_inner_smul_left]
      ring
    have bd : ‖B x + t • fderiv ℝ B x (θ:Space)‖ ≤ M+S*M := by
      refine (norm_add_le ..).trans (add_le_add l.1 ?_)
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_mul ht.2 (((fderiv ℝ B x).le_opNorm _).trans
        (by rw [show ‖(θ:Space)‖ = 1 by simp,mul_one]; exact l.2))
        (norm_nonneg _) (ht.1.trans ht.2)
    rw [eq,← ofReal_norm_eq_eNorm]
    refine (ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm_eq_eNorm (A _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal bd) (d _)
  rw [eNorm_mul,Real.eNorm_of_nonneg ht.1,h]
  exact mul_le_mul_right ((eNorm_add_le _ _).trans
    (add_le_add (surface_le g m d (n θ) y) (surface_le f m d (j θ) y))) _

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
