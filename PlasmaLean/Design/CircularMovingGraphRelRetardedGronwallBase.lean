/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSize
public import PlasmaLean.Design.CircularMovingGraphRelCapStopHit

/-! # Gronwall bound on the retarded field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff

variable {A H S τ T : ℝ}

theorem scalar_gronwall {g : ℝ → ℝ} (cg : Continuous g) (pg : ∀ x, 0 ≤ g x)
    {B D : ℝ} (pb : 0 ≤ B) (pd : 0 ≤ D) (l : τ ≤ S)
    (h : ∀ x ∈ Icc 0 τ, g x ≤ B + D * ∫ y in (0:ℝ)..x, g y)
    (x : ℝ) (hx : x ∈ Icc 0 τ) : g x ≤ B * Real.exp (D*S) := by
  let F := fun z => B + D * ∫ y in (0:ℝ)..z, g y
  have d (z : ℝ) : HasDerivAt F (D * g z) z :=
    ((intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 z)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_mul D).const_add B
  have a : ‖F 0‖ ≤ B := by simp [F,abs_of_nonneg pb]
  have b (z : ℝ) (hz : z ∈ Ico 0 τ) : ‖D * g z‖ ≤ D * ‖F z‖ + 0 := by
    rw [Real.norm_of_nonneg (mul_nonneg pd (pg z)),add_zero]
    exact mul_le_mul_of_nonneg_left ((h z (Ico_subset_Icc_self hz)).trans (le_abs_self (F z))) pd
  have u := norm_le_gronwallBound_of_norm_deriv_right_le (f':=fun y => D*g y)
    (continuous_iff_continuousAt.mpr fun z => (d z).continuousAt).continuousOn
    (fun y _ => (d y).hasDerivWithinAt) a b x hx
  rw [gronwallBound_ε0,sub_zero] at u
  exact (h x hx).trans ((le_abs_self (F x)).trans (u.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx.2.trans l) pd)) pb)))

theorem summed_components {v : Space} (p : 0 ≤ A)
    (h : ∀ i : Fin 3, |⟪v,EuclideanSpace.single i 1⟫| ≤ A) : ‖v‖ ≤ 3*A := by
  have a (i : Fin 3) : ‖v i‖ ^ 2 ≤ A^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial,
      Real.norm_eq_abs] using h i
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,(Finset.sum_le_sum (fun i _ => a i)).trans ?_⟩
  simp
  nlinarith [sq_nonneg A]

theorem read_bound {B : ℝ} (k : MaxwellGroup.Kernel) (read : Fiber →L[ℝ] Space)
    (u v : MaxwellGroup.State) (x : Space) (p : 0 ≤ B)
    (a : ‖read (k.observe v x)‖ ≤ A)
    (h : ∀ i : Fin 3, |⟪read (k.observe (u-v) x),EuclideanSpace.single i 1⟫| ≤ B) :
    ‖read (k.observe u x)‖ ≤ A + 3*B := by
  have g : k.observe (u-v) x = k.observe u x - k.observe v x := by
    unfold MaxwellGroup.Kernel.observe
    rw [← integral_sub (k.observe_int u x) (k.observe_int v x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with y e
    rw [e,Pi.sub_apply,smul_sub]
  have b := summed_components p h
  rw [g,map_sub] at b
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add b a).trans_eq (add_comm _ _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
