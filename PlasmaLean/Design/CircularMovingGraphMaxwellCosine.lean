/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffDual
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # The wave cosine as derivative of the spherical average -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel

theorem sine_bound (t : ℝ) {ξ : Space} (p : ξ ≠ 0) : ‖(sine ξ t:ℂ)‖ ≤ |t| := by
  rw [Complex.norm_real,Real.norm_eq_abs,sine,abs_div,abs_of_pos (nonzero p),
    div_le_iff₀ (nonzero p)]
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul,abs_of_pos (nonzero p),mul_comm])

/-- Differentiate the odd wave against arbitrary finite-energy data.
The multiplier bound is uniform in frequency. -/
theorem cosine_pairing (U W : State) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ((r:ℂ)/(4*π)) * (∫ ω : Ray,
      inner ℂ U (moved (r • (ω:Space)) W) ∂sphereLaw))
      (∫ ξ, (Real.cos (freq ξ * t):ℂ) * inner ℂ (fourier U ξ) (fourier W ξ)) t := by
  simp_rw [pairing_sphere]
  let g := fun ξ => inner ℂ (fourier U ξ) (fourier W ξ)
  have i : Integrable g volume := L2.integrable_inner _ _
  have j (s : ℝ) : Integrable (fun ξ => (sine ξ s : ℂ) * g ξ) volume :=
    i.bdd_mul (show Measurable (fun ξ => (sine ξ s : ℂ)) from by
      unfold sine freq; fun_prop).aestronglyMeasurable (nonzero_ae.mono fun _ p => sine_bound s p)
  have a : Continuous (fun ξ => (Real.cos (freq ξ * t) : ℂ)) := by unfold freq; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ξ => (sine ξ s : ℂ) * g ξ)
    (F' := fun s ξ => (Real.cos (freq ξ * s) : ℂ) * g ξ)
    univ_mem (Eventually.of_forall fun s => (j s).aestronglyMeasurable) (j t)
    (a.aestronglyMeasurable.mul i.aestronglyMeasurable) ?_ i.norm ?_).2
  · filter_upwards with ξ s _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  filter_upwards [nonzero_ae] with ξ p s _
  have e : HasDerivAt (fun y => sine ξ y) (Real.cos (freq ξ * s)) s := by
    have k := ((hasDerivAt_id' s).const_mul (freq ξ)).sin.div_const (freq ξ)
    rwa [mul_one,mul_div_cancel_right₀ _ (nonzero p).ne'] at k
  exact e.ofReal_comp.mul_const _

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
