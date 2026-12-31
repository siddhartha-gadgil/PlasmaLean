/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialTest

/-! # Exterior point-source kernels are orthogonal to the smoothing error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- Newton potential of a point source with unit scalar strength. -/
def pole (y x : Space) := ‖x-y‖⁻¹

theorem pole_harmonic {x y : Space} (m : x ≠ y) : HarmonicAt (pole y) x := by
  have d : -y + (1:ℝ) • x ≠ 0 := by
    simpa [add_comm,sub_eq_add_neg] using sub_ne_zero.mpr m
  have j := (TauCeti.harmonicAt_comp_const_add_smul_iff (-y) one_ne_zero).mpr
    (TauCeti.harmonicAt_norm_rpow_two_sub_finrank d)
  rw [finrank_euclideanSpace_fin] at j
  norm_num at j
  unfold pole
  simpa only [sub_eq_add_neg,add_comm,Real.rpow_neg_one] using j

theorem pole_derivative {x y : Space} (m : x ≠ y) (e Z : Space) :
    fderiv ℝ (pole y) x (cross e Z) = ⟪currentKernel x y e,Z⟫ := by
  have n := sub_ne_zero.mpr m
  have d := norm_ne_zero_iff.mpr n
  have l : DifferentiableAt ℝ (fun x : Space => x-y) x :=
    (differentiableAt_id (𝕜:=ℝ)).sub_const y
  have g : DifferentiableAt ℝ (fun x : Space => ‖x‖) (x-y) := norm_differentiable n
  have b : DifferentiableAt ℝ (fun r : ℝ => r⁻¹) ‖x-y‖ := differentiableAt_inv d
  have k (a : Space) : ⟪a,cross e Z⟫ = -⟪cross e a,Z⟫ := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,cross,crossProduct]
    ring
  change fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ ((fun u : Space => ‖u‖) ∘
    fun z : Space => z-y)) x (cross e Z) = _
  rw [fderiv_comp x b (g.comp x l),fderiv_comp x g l,fderiv_sub_const,
    show fderiv ℝ (fun z : Space => z) x = _ from (hasFDerivAt_id (𝕜:=ℝ) x).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,fderiv_inv,fderiv_norm_apply n,k,currentKernel,
    real_inner_smul_left,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  simp only [Function.comp_apply]
  field_simp

/-- The self-field change has zero pairing with the Biot–Savart
kernel at any source outside its closed support tube. -/
theorem kernel_orthogonal (u : Traces v) (p : 0 < r) {y : Space}
    (m : y ∉ cthickening r (outsideRegion v)) (e : Space) :
    (∫ x, ⟪currentKernel x y e,smoothField r (selfField v) x - selfField v x⟫) = 0 := by
  have cp : IsCompact (cthickening r (outsideRegion v)) := by
    rw [← cthickening_closure]
    exact v.v.dom.co.cthickening
  have sub : cthickening r (outsideRegion v) ⊆ ({y} : Set Space)ᶜ := by
    intro x hx e
    rw [mem_singleton_iff] at e
    exact m (e ▸ hx)
  obtain ⟨χ,s,_,one,k,t⟩ := cp.exists_contDiff_cutoff_eventuallyEq_one isClosed_singleton.isOpen_compl sub
  let ψ := fun x => χ x * pole y x
  have eq (x) (i : x ∈ cthickening r (outsideRegion v)) : ψ =ᶠ[𝓝 x] pole y := by
    filter_upwards [one x i] with z j
    simp [ψ,j]
  have d : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases j : x ∈ tsupport χ
    · exact (s.of_le (by simp)).contDiffAt.mul
        ((pole_harmonic (t j : x ≠ y)).1.of_le (by norm_num))
    have h : ψ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds j] with z hz
      simp [ψ,image_eq_zero_of_notMem_tsupport hz]
    exact contDiffAt_const.congr_of_eventuallyEq h
  have a : HarmonicOnNhd ψ (cthickening r (outsideRegion v)) := fun x hx =>
    (harmonicAt_congr_nhds (eq x hx)).mpr (pole_harmonic (sub hx))
  refine (integral_congr_ae ?_).trans (test_eq u p d k.mul_right a e)
  filter_upwards with x
  by_cases b : x ∈ cthickening r (outsideRegion v)
  · rw [(eq x b).fderiv_eq,pole_derivative (sub b)]
  have z : x ∉ thickening r (faces v) :=
    fun j => b (cover v r (thickening_subset_cthickening _ _ j))
  rw [unchanged p z,sub_self,inner_zero_right,show cross e 0 = 0 from
    (crossBilinear e).map_zero,map_zero]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
