/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCurrentPersistence
public import PlasmaLean.Design.CircularMovingGraphMovedFramePair

/-! # Quantitative field trace neighbourhoods in both torus charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
theorem smooth_eval (l : ℝ) :
    ContDiff ℝ 1 (fun z : VectorModes × Plane => l • evaluated z.1 z.2) := by
  suffices h : ContDiff ℝ 1 (fun z : VectorModes × Plane => evaluated z.1 z.2) from
    (contDiff_const (c := l)).smul h
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (f := fun z : VectorModes × Plane => fun j => synthesis 18 (z.1 j) z.2)
  apply contDiff_pi.mpr
  intro j
  exact (synthesis_joint (s := 18) (m := 1) (by norm_num)).comp
    (f := fun z : VectorModes × Plane => (z.1 j,z.2))
    (((contDiff_apply ℝ (fun _ : Fin 3 => ScalarModes) j).comp contDiff_fst).prodMk contDiff_snd)

theorem jet_eval (l : ℝ) :
    Continuous (fun z : VectorModes × Plane =>
      fderiv ℝ (fun q => l • evaluated z.1 q) z.2) := by
  let F := fun z : VectorModes × Plane => l • evaluated z.1 z.2
  have r : ContDiff ℝ 1 F := smooth_eval l
  let I := ContinuousLinearMap.inr ℝ VectorModes Plane
  have eq (z : VectorModes × Plane) :
      fderiv ℝ (fun q => l • evaluated z.1 q) z.2 = (fderiv ℝ F z).comp I :=
    ((r.differentiable one_ne_zero _).hasFDerivAt.comp z.2
      (f := fun q => (z.1,q))
      ((hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id _))).fderiv
  simp_rw [eq]
  exact (r.continuous_fderiv one_ne_zero).clm_comp continuous_const

def C1 (η : ℝ) (Y B : Plane → Space) : Prop :=
  ∀ q ∈ angularCell, ‖Y q - B q‖ < η ∧ ‖fderiv ℝ Y q - fderiv ℝ B q‖ < η


private theorem near_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup Z] {f : X × Y → Z} {K : Set Y} (h : Continuous f)
    (c : IsCompact K) {η : ℝ} (p : 0 < η) (A : X) :
    ∀ᶠ B in 𝓝 A, ∀ q ∈ K, ‖f (B,q) - f (A,q)‖ < η := by
  have o : IsOpen {z : X × Y | ‖f z - f (A,z.2)‖ < η} :=
    isOpen_lt (h.sub (h.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
  obtain ⟨u,_,a,_,b,v,g⟩ := generalized_tube_lemma (isCompact_singleton (x:=A)) c o
    (by rintro ⟨x,q⟩ ⟨h,_⟩; change x = A at h; simp [h,p])
  filter_upwards [a.mem_nhds (b rfl)] with x h q j using g (show (x,q) ∈ _ from ⟨h,v j⟩)

theorem near_one (l : ℝ) {η : ℝ} (p : 0 < η) (A : VectorModes) :
    ∀ᶠ B in 𝓝 A, C1 η (fun q => l • evaluated B q) (fun q => l • evaluated A q) := by
  have c : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  filter_upwards [near_map (smooth_eval l).continuous c p A,near_map (jet_eval l) c p A]
    with B u v q h using ⟨u q h,v q h⟩

end PeriodAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
