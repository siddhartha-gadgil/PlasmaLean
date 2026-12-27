/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellFluxWeight
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Energy inventories on arbitrary regions and a weak definition of signed flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

open Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {A D : Set X}

/-- Smooth cutoffs supported on the compact closure of an internal open set.
Taking powers of a smooth complement avoids any boundary trace theorem. -/
theorem region_cutoffs (op : IsOpen A) (off : closure A ⊆ D) (cp : IsCompact (closure A)) :
    ∃ χ : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ D ∧ ∀ x, χ n x ∈ Icc 0 1) ∧
      ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x)) := by
  obtain ⟨f,s,c,b⟩ := op.exists_contDiff_support_eq (n := ⊤)
  let χ := fun (n : ℕ) (x : X) => 1-(1-f x)^n
  have bf (x : X) : f x ∈ Icc 0 1 := b (mem_range_self x)
  have z {x : X} (hx : x ∉ A) : f x = 0 := by
    rw [← s] at hx
    exact Function.notMem_support.mp hx
  have inc (n : ℕ) : tsupport (χ n) ⊆ closure A := by
    apply closure_mono
    intro x hx
    by_contra h
    exact hx (by simp [χ,z h])
  refine ⟨χ,fun n => ⟨?_,cp.of_isClosed_subset (isClosed_tsupport _) (inc n),
    (inc n).trans off,?_⟩,?_⟩
  · exact contDiff_const.sub ((contDiff_const.sub c).pow n)
  · intro x
    have u := (bf x).1
    have v := (bf x).2
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr v) (by linarith)),
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr v) _)⟩
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    rw [← s] at hx
    have p := lt_of_le_of_ne (bf x).1 (Ne.symm (Function.mem_support.mp hx))
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (bf x).2)
      (sub_lt_self (1:ℝ) p)
    simpa only [sub_zero] using (t.const_sub (1:ℝ))
  simp [χ,z hx,indicator_of_notMem hx]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [FiniteDimensional ℝ X] in
/-- E8. The divergence is given weakly on D. Any bounded smooth indicator
approximation has the same limiting outward flux, without differentiating
the indicator or evaluating the flux on the boundary. -/
theorem weak_flux {U V B : X → ℝ} {P : X → X}
    (i : Integrable U μ) (j : Integrable V μ) (k : Integrable B μ)
    (weak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      -(∫ x, fderiv ℝ φ x (P x) ∂μ) =
      ∫ x, φ x * (U x - V x + B x) ∂μ)
    (ma : MeasurableSet A) (χ : ℕ → X → ℝ)
    (h : ∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      tsupport (χ n) ⊆ D ∧ ∀ x, χ n x ∈ Icc 0 1)
    (t : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x))) :
    Tendsto (fun n => -(∫ x, fderiv ℝ (χ n) x (P x) ∂μ)) atTop
      (𝓝 ((∫ x in A, U x - V x ∂μ) + ∫ x in A, B x ∂μ)) := by
  let w := fun x => U x - V x + B x
  have iw : Integrable w μ := (i.sub j).add k
  have ij : Integrable (fun x => U x - V x) μ := i.sub j
  rw [← integral_add ij.integrableOn k.integrableOn,← integral_indicator ma]
  simp_rw [fun n => weak (χ n) (h n).1 (h n).2.1 (h n).2.2.1]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
    (fun n => (h n).1.continuous.aestronglyMeasurable.mul iw.aestronglyMeasurable)
    iw.norm ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ((h n).2.2.2 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((h n).2.2.2 x).2
  filter_upwards [t] with x hx
  convert hx.mul_const (w x) using 2
  by_cases a : x ∈ A <;> simp [a,w]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
