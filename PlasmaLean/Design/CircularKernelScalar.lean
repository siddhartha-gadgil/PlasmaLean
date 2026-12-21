/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothing
public import PlasmaLean.Design.CircularLinearSeries

/-! # Scalar components and Fourier expansion of a periodic smoothing kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real MeasureTheory Filter

/-- The scalar version of the plane-valued averaging operator. -/
def Kernel.scalar (S : Kernel) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ u in (0:ℝ)..2*π, S.k u * f (x+u)

/-- Averaging acts separately on each coordinate. -/
theorem Kernel.coords (S : Kernel) (f : ℝ → Plane) (cf : Continuous f) (x : ℝ) :
    S.apply f x = (S.scalar (fun t => (f t).1) x, S.scalar (fun t => (f t).2) x) := by
  have c : Continuous (fun u => S.k u • f (x+u)) := S.cont.smul (by fun_prop)
  have h := c.intervalIntegrable (0:ℝ) (2*π) (μ := volume)
  exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm h).symm
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm h).symm

/-- The unit-mass kernel fixes the constant Fourier mode. Absolute
summability permits integrating every remaining mode separately. -/
theorem Kernel.scalar_series (S : Kernel) {a : ℕ → ℂ} (ha : SummableWaves a) (m x : ℝ) :
    S.scalar (fun t => m + series a t) x =
      m + ∑' i : ℕ, S.scalar (fun t => (a (i+1)*wave (i+1) t).re) x := by
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a := 0) (b := 2*π)).exists_bound_of_continuousOn
    S.cont.continuousOn
  let F := fun (i : ℕ) (u : ℝ) => S.k u * (a (i+1)*wave (i+1) (x+u)).re
  have c (i : ℕ) : Continuous (F i) := S.cont.mul (by unfold wave; fun_prop)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2*π) (μ := volume) (F := F) (f := fun u => S.k u * series a (x+u))
    (fun i _ => M * ‖a (i+1)‖) (fun i => (c i).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun u hu => by
      unfold F
      rw [norm_mul]
      apply mul_le_mul (hM u (uIoc_subset_uIcc hu)) _ (norm_nonneg _)
        ((norm_nonneg _).trans (hM u (uIoc_subset_uIcc hu)))
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,wave_norm,mul_one]))
    (Eventually.of_forall fun _ _ => (show Summable _ from ha).mul_left M)
    intervalIntegrable_const
    (Eventually.of_forall fun u _ => (ha.eval (x+u)).hasSum.mul_left (S.k u))
  have c₀ : Continuous (fun u => S.k u * m) := S.cont.mul continuous_const
  have c₁ : Continuous (fun u => S.k u * series a (x+u)) :=
    S.cont.mul (ha.cont.comp (continuous_const.add continuous_id))
  simp only [Kernel.scalar,mul_add]
  rw [intervalIntegral.integral_add (c₀.intervalIntegrable ..) (c₁.intervalIntegrable ..),
    intervalIntegral.integral_mul_const,S.mass,one_mul,← h.tsum_eq]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
