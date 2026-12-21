/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTwist

/-! # Making both return perturbations smaller than the twist tolerance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem pressure_small {a : ℝ} (pa : 0 < a) (N E A D : ℝ) :
    ∃ M : ℝ, ∀ L u t : ℝ, M < L → 0 < u → 0 < t → L^2*u^3 = A → L^2*t = D →
      u^2*N < a ∧ t*E < a := by
  have c : Continuous (fun x : ℝ => x^2*N) := by fun_prop
  have e : Continuous (fun x : ℝ => x*E) := by fun_prop
  have n : ∀ᶠ x in 𝓝 (0:ℝ), x^2*N < a ∧ x*E < a :=
    ((c.tendsto 0).eventually (gt_mem_nhds (by simpa using pa : 0^2*N < a))).and
      ((e.tendsto 0).eventually (gt_mem_nhds (by simpa using pa : 0*E < a)))
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp n
  have m : ∀ᶠ L : ℝ in atTop, A < L^2*r^3 ∧ D < L^2*r :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.atTop_mul_const (by positivity : 0 < r^3)).eventually (eventually_gt_atTop A)).and
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.atTop_mul_const pr).eventually (eventually_gt_atTop D))
  obtain ⟨M,hM⟩ := eventually_atTop.1 m
  refine ⟨M,?_⟩
  intro L u t ml pu pt h k
  obtain ⟨b,d⟩ := hM L ml.le
  rw [← h] at b
  rw [← k] at d
  have ur : u < r := by
    by_contra! le
    exact b.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pr.le le _) (sq_nonneg _))
  have tr := lt_of_mul_lt_mul_left d (sq_nonneg _)
  exact ⟨(sub (show u ∈ ball (0:ℝ) r by simpa [abs_of_pos pu] using ur)).1,
    (sub (show t ∈ ball (0:ℝ) r by simpa [abs_of_pos pt] using tr)).2⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
