/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitProfile

/-! # Energy bounds for the nonlinear pullback tensor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


variable {q n : ℕ} {K : Set Space} {A : Space → ℝ → Space →L[ℝ] Space}

private theorem mul_profile (hK : IsCompact K) (p : n ≤ 2*q)
    {a b : Space → ℝ → ℝ} (u : DyProfile q n K a) (v : DyProfile q n K b) :
    DyProfile q n K (fun x t => a x t * b x t) :=
  u.bilinear hK p (ContinuousLinearMap.mul ℝ ℝ) v

private theorem sub_profile (hK : IsCompact K)
    {a b : Space → ℝ → ℝ} (u : DyProfile q n K a) (v : DyProfile q n K b) :
    DyProfile q n K (fun x t => a x t - b x t) := by
  simp_rw [sub_eq_add_neg]
  exact u.add hK (v.linear hK (-(ContinuousLinearMap.id ℝ ℝ)))

/-- The spatial determinant obeys the same dyadic estimates. -/
theorem DyProfile.det (hK : IsCompact K) (p : n ≤ 2*q) (a : DyProfile q n K A) :
    DyProfile q n K (fun x t => (A x t).det) := by
  have e (B : Space →L[ℝ] Space) : B.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis B.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : DyProfile q n K
      (fun x t => A x t (EuclideanSpace.single j 1) i) :=
    a.linear hK ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (E' := Space) Space (EuclideanSpace.single j 1)))
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  repeat' first | apply sub_profile hK | apply DyProfile.add hK |
    apply mul_profile hK p | exact c _ _

set_option maxHeartbeats 340000 in
/-- Uniform invertibility on each compact stencil follows by joint continuity. -/
theorem DyProfile.inv (hK : IsCompact K) (p : n ≤ 2*q) (a : DyProfile q n K A)
    (c : Continuous (Function.uncurry A)) (i : ∀ x t, (A x t).IsInvertible) :
    DyProfile q n K (fun x t => (A x t).inverse) := by
  have ci : Continuous (fun z : Space × ℝ => (A z.1 z.2).inverse) := by
    rw [continuous_iff_continuousAt]
    exact fun z => ((i z.1 z.2).contDiffAt_map_inverse (n := q)).continuousAt.comp (f := Function.uncurry A)
      c.continuousAt
  apply DyProfile.solve (B := fun x t => (A x t).inverse) hK p (ContinuousLinearMap.compL ℝ Space Space Space) a
    (fun t => ci.comp (continuous_id.prodMk (continuous_const (y := t))))
    (fun x hx => ((i x 0).contDiffAt_map_inverse (n := q)).comp (f := Function.uncurry A) _ (a.reg x hx))
  · intro x t
    change (A x t).comp (A x t).inverse = (A x 0).comp (A x 0).inverse
    rw [(i x t).self_comp_inverse,(i x 0).self_comp_inverse]
  intro r
  obtain ⟨C,h⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc (0:ℝ) r))).exists_bound_of_continuousOn
    ci.continuousOn
  refine ⟨C,fun j x hx w => ?_⟩
  have b : r • dyStep j ∈ Icc (0:ℝ) r := by
    have u : dyStep j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have v := dyStep_pos j
    rw [nsmul_eq_mul]
    exact ⟨by positivity,mul_le_of_le_one_right (by positivity) u⟩
  let L := A x (r • dyStep j)
  have e : L.inverse.comp (L.comp w) = w := by
    rw [← ContinuousLinearMap.comp_assoc,(show L.IsInvertible from i _ _).inverse_comp_self]
    rfl
  change ‖w‖ ≤ C * ‖L.comp w‖
  refine (congrArg norm e.symm).le.trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (h (x,r • dyStep j) ⟨hx,b⟩) (norm_nonneg (L.comp w))

/-- Dirichlet pullback for an orientation-preserving Jacobian. -/
theorem DyProfile.tensor (hK : IsCompact K) (p : n ≤ 2*q) (a : DyProfile q n K A)
    (c : Continuous (Function.uncurry A)) (i : ∀ x t, (A x t).IsInvertible)
    (d : ∀ x t, 0 < (A x t).det) :
    DyProfile q n K (fun x t => |(A x t).det| •
      (A x t).inverse.comp (A x t).inverse.adjoint) := by
  simp only [abs_of_pos (d _ _)]
  have b := a.inv hK p c i
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (a.det hK p).bilinear hK p (ContinuousLinearMap.lsmul ℝ ℝ)
    (b.bilinear hK p (ContinuousLinearMap.compL ℝ Space Space Space) (b.linear hK adj))
