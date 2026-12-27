/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffCone
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScale

/-! # Integrating the incident cone against a moving pressure sheet -/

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

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

open ConeGeometry
open scoped ENNReal

variable {F G J N : Plane → Space} {A B : Space → Space} {a : Space → ℝ≥0∞} {M D : ℝ}

theorem cap (c : Continuous J) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ q ∂cellMeasure, ‖J q‖ ≤ M := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,h⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  rw [cellMeasure,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z t
  exact (h z ⟨Ioc_subset_Icc_self t.1,Ioc_subset_Icc_self t.2⟩).trans (le_abs_self _)

def probe (F : Plane → Space) (a : Space → ℝ≥0∞) (x : Space) :=
  ∫⁻ q, ENNReal.ofReal (faceJac F q) * a (F q-x) ∂cellMeasure

theorem probe_meas (c : ContDiff ℝ 2 F) (m : Measurable a) : Measurable (probe F a) := by
  have cf := c.continuous
  have ca := continuous_area c
  unfold probe
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

theorem ofReal_norm_eq_eNorm {X : Type} [NormedAddCommGroup X] (x : X) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← Real.eNorm_of_nonneg (norm_nonneg _),eNorm_norm]
theorem surface_le (c : ContDiff ℝ 2 F) (m : Measurable a) (d : ∀ x, ‖A x‖ₑ ≤ a x)
    (b : ∀ᵐ q ∂cellMeasure, ‖J q‖ ≤ M) (x : Space) :
    ‖surface F J (fun y => A (y-x))‖ₑ ≤ ENNReal.ofReal M * probe F a x := by
  have cf := c.continuous
  have ca := continuous_area c
  unfold surface probe
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [b] with q h
  rw [eNorm_mul, Real.eNorm_of_nonneg (show 0 ≤ faceJac F q from Real.sqrt_nonneg _),
    mul_left_comm (ENNReal.ofReal M)]
  apply mul_le_mul_right
  have j : ‖⟪J q,A (F q-x)⟫‖ₑ ≤ ENNReal.ofReal ‖J q‖ * ENNReal.ofReal ‖A (F q-x)‖ := by
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm_eq_eNorm]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  refine j.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h) ?_)
  rw [ofReal_norm_eq_eNorm]
  exact d _

theorem Represents.cost {U : MaxwellGroup.State} (r : Represents B F G J N)
    (u : ∀ᵐ x, U x = magnetic (B x)) (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (f : ContDiff ℝ 2 F) (g : ContDiff ℝ 2 G)
    (j : ∀ᵐ q ∂cellMeasure, ‖J q‖ ≤ M) (n : ∀ᵐ q ∂cellMeasure, ‖N q‖ ≤ D)
    (m : Measurable a) (d : ∀ x, ‖A x‖ₑ ≤ a x) (t : ℝ) (pt : 0 ≤ t) :
    ‖∫ x, ⟪readE (free t U x),A x⟫‖ₑ ≤ ENNReal.ofReal t *
      (ENNReal.ofReal D * traceCost G a t + ENNReal.ofReal M * traceCost F a t) := by
  rw [r.electric u c k,eNorm_mul,Real.eNorm_of_nonneg (by positivity)]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_self pt (by linarith [Real.pi_gt_three])))
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have p := (probe_meas g m).comp (show Measurable (fun θ : Ray => t • (θ:Space)) by fun_prop)
  change _ ≤ ENNReal.ofReal D * (∫⁻ θ : Ray, probe G a (t • (θ:Space)) ∂sphereLaw) +
    ENNReal.ofReal M * (∫⁻ θ : Ray, probe F a (t • (θ:Space)) ∂sphereLaw)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (show Measurable (fun θ : Ray => ENNReal.ofReal D * probe G a (t • (θ:Space))) from measurable_const.mul p)]
  apply lintegral_mono
  intro θ
  exact (eNorm_add_le _ _).trans (add_le_add (surface_le g m d n _) (surface_le f m d j _))

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
