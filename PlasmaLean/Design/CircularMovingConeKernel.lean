/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedSobolev
public import PlasmaLean.Design.CircularMovingGraphLebesgue

/-! # Differentiation of cone averaging kernels -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift

open Set Fields Filter Topology Metric MeasureTheory
open CoilControl.Newtonian Forms Fields.QSRank

namespace Cone
def unitAxis (i : Fin 3) : Space := EuclideanSpace.single i 1
variable {b : Space → ℝ} {r : ℝ}

/-- Kernel appearing after one derivative with respect to scale. -/
def axis (b : Space → ℝ) (i : Fin 3) (z : Space) := z i * b z

theorem axis_reg (cb : ContDiff ℝ 2 b) (i : Fin 3) : ContDiff ℝ 2 (axis b i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.mul cb

theorem axis_sub (b : Space → ℝ) (i : Fin 3) : tsupport (axis b i) ⊆ tsupport b := by
  apply closure_mono
  intro z hz
  exact fun he => hz (by simp [axis,show b z = 0 from he])

theorem scaled_reg (cb : ContDiff ℝ 2 b) (y : Space) (r : ℝ) :
    ContDiff ℝ 2 (scaled b y r) :=
  contDiff_const.mul (cb.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub contDiff_const)))

theorem scaled_sub (b : Space → ℝ) (y : Space) (pr : 0 < r) :
    tsupport (scaled b y r) ⊆ (fun z => y + r • z) '' tsupport b := by
  have c : Continuous (fun x : Space => r⁻¹ • (x-y)) := by fun_prop
  have sub : tsupport (scaled b y r) ⊆ (fun x : Space => r⁻¹ • (x-y)) ⁻¹' tsupport b := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage c)
    intro x hx
    exact subset_closure (show r⁻¹ • (x-y) ∈ Function.support b from
      fun e => hx (by simp [scaled,e]))
  intro x hx
  exact ⟨_,sub hx,by simp [smul_inv_smul₀ pr.ne']⟩

theorem scaled_compact (kb : HasCompactSupport b) (y : Space) (pr : 0 < r) :
    HasCompactSupport (scaled b y r) :=
  (kb.isCompact.image (show Continuous (fun z => y + r • z) by fun_prop)).of_isClosed_subset
    (isClosed_tsupport _) (scaled_sub b y pr)

theorem axis_deriv (cb : ContDiff ℝ 2 b) (y x : Space) (r : ℝ) (i : Fin 3) :
    let z := r⁻¹ • (x-y)
    fderiv ℝ (scaled (axis b i) y r) x (unitAxis i) =
      r⁻¹^4 * (b z + z i * fderiv ℝ b z (unitAxis i)) := by
  let g := fun z : Space => r⁻¹ • (z-y)
  have dg : HasFDerivAt g (r⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).sub_const y).const_smul r⁻¹
  have db := (cb.differentiable (by norm_num) (g x)).hasFDerivAt.comp x dg
  have di := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x dg
  have d := (di.mul db).const_smul (r⁻¹^3)
  change fderiv ℝ (fun x => r⁻¹^3 • ((EuclideanSpace.proj i (g x)) * b (g x))) _ _ = _
  erw [d.fderiv]
  simp [g,unitAxis,smul_apply]
  ring

/-- A scale derivative equals the negative sum of three spatial
derivatives of kernels supported on the same cone. -/
theorem scale_deriv (cb : ContDiff ℝ 2 b) (y x : Space) (pr : 0 < r) :
    HasDerivAt (fun t => scaled b y t x)
      (-(∑ i, fderiv ℝ (scaled (axis b i) y r) x (unitAxis i))) r := by
  let z := r⁻¹ • (x-y)
  have d := (hasDerivAt_id' r).inv pr.ne'
  have m := (cb.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt r
    (d.smul_const (x-y))
  convert (d.pow 3).mul m using 1
  · rfl
  simp only [axis_deriv cb,Fin.sum_univ_three]
  have e : (-1/r^2) • (x-y) = (-r⁻¹) • z := by
    unfold z
    rw [smul_smul,show -1/r^2 = -r⁻¹ * r⁻¹ by field_simp]
  have w : z = z 0 • unitAxis 0 + z 1 • unitAxis 1 + z 2 • unitAxis 2 := by
    ext i
    fin_cases i <;> simp [unitAxis]
  rw [e,map_smul,congrArg (fderiv ℝ b z) w]
  unfold z
  simp only [map_add,map_smul,smul_eq_mul]
  norm_num
  ring

end Cone
end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
