/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainMass

/-! # The divided time increment of the symmetrizer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

open Chain

/-- The varying metric has a uniformly bounded discrete rate even
as the signed time step tends to zero. -/
theorem Symmetric.mass_rate (a : Symmetric A ν)
    (h : ∀ i, Controlled (fun o x => u o x i))
    (b : ∀ i, Sup (fun o x => v o x i)) {δ : Ω → ℝ}
    (p : ∀ o, 0 < |δ o|) (q : ∀ o, |δ o| ≤ 1) (i : ι) :
    Sup (fun o x => (ν i (u o x + δ o • v o x) - ν i (u o x))/δ o) := by
  obtain ⟨B,_,e⟩ := state_bound (sup_value h)
  obtain ⟨D,d,k⟩ := state_bound b
  obtain ⟨C,c⟩ := (isCompact_closedBall (0 : ι → ℝ) (B+D)).exists_bound_of_continuousOn
    ((a.metric i).continuous_fderiv (by simp)).continuousOn
  let L := max 0 C
  have l : 0 ≤ L := le_max_left _ _
  refine ⟨?_,L*D,mul_nonneg l d,?_⟩
  · intro o
    have s := sup_smooth (sup_value h) o
    have z := (a.metric i).comp (s.add ((sup_smooth b o).const_smul (δ o)))
    exact (z.sub ((a.metric i).comp s)).div_const (δ o)
  intro o x
  have r : ‖δ o • v o x‖ ≤ D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (q o) (k o x) (norm_nonneg _) zero_le_one).trans_eq (one_mul D)
  have m := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (a.metric i).differentiable (by simp) z)
    (fun z hz => (c z hz).trans (le_max_right 0 C))
    (convex_closedBall (0 : ι → ℝ) (B+D))
    (state_mem ((e o x).trans (le_add_of_nonneg_right d)))
    (state_mem ((norm_add_le _ _).trans (add_le_add (e o x) r)))
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at m
  rw [abs_div,div_le_iff₀ (p o),← Real.norm_eq_abs]
  refine m.trans ?_
  rw [mul_assoc,mul_comm D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k o x) (p o).le) l

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
