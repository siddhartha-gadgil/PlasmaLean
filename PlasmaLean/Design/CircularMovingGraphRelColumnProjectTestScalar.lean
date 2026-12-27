/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestPair

/-! # A compactly supported C¹ extension of the scalar test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T : ℝ} {φ a b : ℝ → ℝ → ℝ}

theorem scalar_smooth (h : Line.Partials φ a b) : ContDiff ℝ 1 (Function.uncurry φ) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun z => (h.derivative z).differentiableAt,?_⟩
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have d : fderiv ℝ (Function.uncurry φ) = fun z =>
      (ContinuousLinearMap.toSpanSingleton ℝ (a z.1 z.2)).comp p +
      (ContinuousLinearMap.toSpanSingleton ℝ (b z.1 z.2)).comp q := by
    funext z
    rw [(h.derivative z).fderiv]
    rfl
  rw [d]
  exact (((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp h.ca).clm_comp
    (continuous_const (y:=p))).add
      (((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp h.cb).clm_comp
        (continuous_const (y:=q)))

/-- The scalar cutoff hypothesis is imposed only on the pulse itself.
Extend to a genuinely compact test without changing any interior derivatives. -/
theorem scalar_compact (h : Line.Partials φ a b) (k : Line.Window T φ) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ z, z.1 ∈ Icc 0 T → F z = φ z.1 z.2 := by
  obtain ⟨R,g⟩ := k
  let r : ℝ := |T| + |R| + 1
  have p : 0 < r := by unfold r; positivity
  let χ : ContDiffBump (0:ℝ) := ⟨r,r+1,p,lt_add_one _⟩
  let F := fun z : ℝ × ℝ => χ z.1 * χ z.2 * φ z.1 z.2
  have c := χ.contDiff (n:=1)
  refine ⟨F,((c.comp contDiff_fst).mul (c.comp contDiff_snd)).mul (scalar_smooth h),?_,?_⟩
  · refine HasCompactSupport.intro (χ.hasCompactSupport.prod χ.hasCompactSupport) ?_
    intro z nz
    by_contra h
    apply nz
    exact ⟨subset_tsupport _ (show χ z.1 ≠ 0 from fun a => h (by simp [F,a])),
      subset_tsupport _ (show χ z.2 ≠ 0 from fun a => h (by simp [F,a]))⟩
  intro z v
  have t : z.1 ∈ closedBall (0:ℝ) χ.rIn := by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg v.1]
    change z.1 ≤ |T| + |R| + 1
    linarith [v.2,le_abs_self T,abs_nonneg R]
  by_cases l : R < |z.2|
  · simp [F,g _ v _ l]
  have u : z.2 ∈ closedBall (0:ℝ) χ.rIn := by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    change |z.2| ≤ |T| + |R| + 1
    linarith [le_abs_self R,abs_nonneg T]
  simp [F,χ.one_of_mem_closedBall t,χ.one_of_mem_closedBall u]

theorem scalar_derivative (h : Line.Partials φ a b) {F : ℝ × ℝ → ℝ}
    (k : ∀ z, z.1 ∈ Icc 0 T → F z = φ z.1 z.2)
    {z : ℝ × ℝ} (l : z.1 ∈ Ioo 0 T) (u v : ℝ) :
    fderiv ℝ F z (u,v) = u * a z.1 z.2 + v * b z.1 z.2 := by
  have r : F =ᶠ[𝓝 z] Function.uncurry φ := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds l] with x e
    exact k _ (Ioo_subset_Icc_self e)
  rw [r.fderiv_eq,(h.derivative z).fderiv]
  rfl

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
