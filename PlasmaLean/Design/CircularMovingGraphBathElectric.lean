/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEntropyFlux

public import PlasmaLean.Design.CircularMovingGraphWaveConservation
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Electric work for a common grounded Poisson field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set
open scoped RealInnerProductSpace

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The inner product in V is the Dirichlet energy pairing. The operator J
maps a potential to its negative gradient. The charge functional is tested
against every grounded potential and the initial charge is zero. -/
theorem electric_work (J : V →L[ℝ] H) (φ : ℝ → V) (j : ℝ → H) (ρ : ℝ → V → ℝ)
    {T : ℝ} (pt : 0 ≤ T) (cj : ContinuousOn j (Icc 0 T))
    (poisson : ∀ t ∈ Icc 0 T, ∀ y, ⟪φ t,y⟫ = ρ t y)
    (balance : ∀ t ∈ Icc 0 T, ∀ y, ρ t y = -⟪∫ s in (0:ℝ)..t, j s,J y⟫) :
    ‖φ T‖^2 / 2 = -(∫ t in (0:ℝ)..T, ⟪j t,J (φ t)⟫) := by
  let k (t : ℝ) := j (max 0 (min t T))
  have ck : Continuous k := cj.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun t => ⟨le_max_left _ _,max_le pt (min_le_right _ _)⟩)
  have ek (t : ℝ) (ht : t ∈ Icc 0 T) : k t = j t := by
    simp only [k,min_eq_left ht.2,max_eq_right ht.1]
  let P (t : ℝ) := -(J.adjoint (∫ s in (0:ℝ)..t, k s))
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) : P t = φ t := by
    have e : (∫ s in (0:ℝ)..t, k s) = ∫ s in (0:ℝ)..t, j s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun s hs => ek s (Icc_subset_Icc_right ht.2 hs)
    apply ext_inner_right ℝ
    intro y
    rw [poisson t ht,balance t ht]
    unfold P
    rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left,e]
  have d (t : ℝ) : HasDerivAt P (-J.adjoint (k t)) t :=
    (J.adjoint.hasFDerivAt.comp_hasDerivAt t
      (intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable 0 t)
        (ck.stronglyMeasurableAtFilter _ _) ck.continuousAt)).neg
  have h (t : ℝ) :
      HasDerivAt (fun s => ‖P s‖^2 / 2) (-⟪k t,J (P t)⟫) t := by
    simp only [div_eq_mul_inv]
    convert (d t).norm_sq.mul_const (2:ℝ)⁻¹ using 1
    rw [real_inner_comm _ (P t),inner_neg_left,ContinuousLinearMap.adjoint_inner_left]
    ring
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have ci : Continuous (fun t => -⟪k t,J (P t)⟫) :=
    (ck.inner (J.continuous.comp cp)).neg
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) (ci.intervalIntegrable 0 T)
  have e : (∫ t in (0:ℝ)..T, ⟪k t,J (P t)⟫) =
      ∫ t in (0:ℝ)..T, ⟪j t,J (φ t)⟫ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pt]
    intro t ht
    dsimp only
    rw [ek t ht,eq t ht]
  have z : P 0 = 0 := by simp [P]
  rw [intervalIntegral.integral_neg,e,eq T (right_mem_Icc.mpr pt),z,norm_zero] at a
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
