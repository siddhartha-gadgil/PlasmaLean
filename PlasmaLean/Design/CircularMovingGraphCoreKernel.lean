/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoreRepresentation
public import PlasmaLean.Design.CircularMovingGraphNearTraces
public import PlasmaLean.Design.CircularMovingSynthesisJoint

/-! # Uniform interior control from the moving boundary traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

open CoilControl.Newtonian

private theorem vector_joint {X : Type} [TopologicalSpace X] {A : X → VectorModes}
    {q : X → Plane} (ha : Continuous A) (hq : Continuous q) :
    Continuous (fun x => vectorEval (s := 18) (by norm_num) (q x) (A x)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
    (f := fun x j => synthesis 18 (A x j) (q x))
  apply continuous_pi
  intro j
  exact (synthesis_joint (s := 18) (m := 0) (by norm_num)).continuous.comp
    (((continuous_apply j).comp ha).prodMk hq)

private theorem tensor_cont {Z : Type} [TopologicalSpace Z] (p : Z)
    {a b c d : Z → Space} (u : Space)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cd : ContinuousAt d p) :
    ContinuousAt (fun z => ⟪⟪d z,u⟫ • a z - (⟪d z,a z⟫ • u - ⟪a z,u⟫ • d z),
        cross (b z) (c z)⟫) p := by
  have x : ContinuousAt (fun z => cross (b z) (c z)) p :=
    ((crossBilinear.continuous.comp cb).clm_apply cc).continuousAt
  exact ContinuousAt.inner
    (ContinuousAt.sub (ContinuousAt.smul (cd.inner (𝕜 := ℝ) (continuousAt_const (y := u))) ca.continuousAt)
      (ContinuousAt.sub (ContinuousAt.smul (cd.inner (𝕜 := ℝ) ca.continuousAt) (continuousAt_const (y := u)))
        (ContinuousAt.smul (ca.continuousAt.inner (𝕜 := ℝ) (continuousAt_const (y := u))) cd))) x

private theorem kernel_continuous (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b) (l : ℝ) (u : Space)
    (p : (ScalarModes × VectorModes) × Space × Plane)
    (ne : p.2.1 ≠ i.chart (synthesis 19 p.1.1) p.2.2) :
    ContinuousAt (fun z : (ScalarModes × VectorModes) × Space × Plane =>
      coreKernel (i.chart (synthesis 19 z.1.1)) (l • evaluated z.1.2) z.2.1 u z.2.2) p := by
  let Z := (ScalarModes × VectorModes) × Space × Plane
  have a : Continuous (fun z : Z => i.chart (synthesis 19 z.1.1) z.2.2) :=
    (i.ak.continuous.comp continuous_snd.snd).add
      (((synthesis_joint (m := 0) (s := 19) (by norm_num)).continuous.comp
        (continuous_fst.fst.prodMk continuous_snd.snd)).smul
          ((i.meridional_smooth pos (n := 1)).continuous.comp continuous_snd.snd))
  have c (e : Plane) : Continuous
      (fun z : Z => fderiv ℝ (i.chart (synthesis 19 z.1.1)) z.2.2 e) := by
    obtain ⟨T,cT,ev⟩ := i.chart_tangent pos e
    simp_rw [← ev]
    exact vector_joint (cT.continuous.comp continuous_fst.fst) continuous_snd.snd
  have b : Continuous (fun z : Z => (l • evaluated z.1.2) z.2.2) :=
    (continuous_const (y := l)).smul (vector_joint continuous_fst.snd continuous_snd.snd)
  have d : ContinuousAt
      (fun z : Z => inverseCube (z.2.1 - i.chart (synthesis 19 z.1.1) z.2.2)) p :=
    (inverseCube_contDiffOn.continuousOn.continuousAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr ne))).comp (f := fun z : Z => z.2.1 - i.chart (synthesis 19 z.1.1) z.2.2) (continuous_snd.fst.sub a).continuousAt
  exact tensor_cont p u b (c (1,0)) (c (0,1)) d

/-- Uniform control of the scalar field kernel on each compact interior set. -/
theorem coreKernel_uniform (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    (l : ℝ) (A : VectorModes) {S : Set Space} (cp : IsCompact S)
    (sub : S ⊆ core i.R i.z) (u : Space) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ z : ScalarModes × VectorModes in 𝓝 (0,A), ∀ y ∈ S,
      |(∫ q, coreKernel (i.chart (synthesis 19 z.1)) (l • evaluated z.2) y u q ∂cellMeasure) -
       (∫ q, coreKernel i.toTestFace.map (l • evaluated A) y u q ∂cellMeasure)| < ε := by
  let Z := ScalarModes × VectorModes
  let z₀ : Z := (0,A)
  let f := fun p : Z × Space × Plane =>
    coreKernel (i.chart (synthesis 19 p.1.1)) (l • evaluated p.1.2) p.2.1 u p.2.2
  let δ := ε / (cellMeasure.real univ + 1)
  have pd : 0 < δ := by unfold δ; positivity
  have k : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  let W := {p : Z × Space × Plane | p.2.1 ≠ i.chart (synthesis 19 p.1.1) p.2.2 ∧
    |f p - f (z₀,p.2)| < δ}
  have cover : {z₀} ×ˢ (S ×ˢ angularCell) ⊆ interior W := by
    rintro ⟨z,y,q⟩ ⟨rfl : z = z₀,hy,_⟩
    have ne : y ≠ i.chart (synthesis 19 z₀.1) q := by
      rw [show z₀.1 = 0 from rfl,i.chart_zero (by norm_num)]
      exact fun h => pathComponentIn_subset (sub hy) ⟨q,h.symm⟩
    have c : ContinuousAt f (z₀,y,q) := kernel_continuous i pos l u _ ne
    have d : ContinuousAt (fun p : Z × Space × Plane => f (z₀,p.2)) (z₀,y,q) :=
      c.comp (x := (z₀,y,q)) (g := f) (f := fun p : Z × Space × Plane => (z₀,p.2)) (continuousAt_const.prodMk_nhds continuousAt_snd)
    have a : Continuous (fun p : Z × Space × Plane => i.chart (synthesis 19 p.1.1) p.2.2) :=
      (i.ak.continuous.comp continuous_snd.snd).add
        (((synthesis_joint (m := 0) (s := 19) (by norm_num)).continuous.comp
          (continuous_fst.fst.prodMk continuous_snd.snd)).smul
            ((i.meridional_smooth pos (n := 1)).continuous.comp continuous_snd.snd))
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (isOpen_ne_fun continuous_snd.fst a |>.mem_nhds ne)
      ((c.sub d).abs.eventually (gt_mem_nhds (by simpa using pd)))
  obtain ⟨U,V,op,_,uz,sv,w⟩ := generalized_tube_lemma isCompact_singleton (cp.prod k)
    isOpen_interior cover
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  have ez := uz (mem_singleton z₀)
  filter_upwards [op.mem_nhds ez] with z hz y hy
  have near (t : Z) (ht : t ∈ U) (q) (hq : q ∈ angularCell) : (t,y,q) ∈ W :=
    interior_subset (w ⟨ht,sv ⟨hy,hq⟩⟩)
  have int (t : Z) (ht : t ∈ U) : Integrable (fun q => f (t,y,q)) cellMeasure := by
    rw [m]
    apply ContinuousOn.integrableOn_compact k
    intro q hq
    have c : ContinuousAt f (t,y,q) := kernel_continuous i pos l u _ (near t ht q hq).1
    exact (c.comp (f := fun q => (t,y,q))
      (continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_id))).continuousWithinAt
  have small : |(∫ q, f (z,y,q) ∂cellMeasure) - ∫ q, f (z₀,y,q) ∂cellMeasure| < ε := by
    rw [← integral_sub (int z hz) (int z₀ ez),← Real.norm_eq_abs]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := δ) ?_) ?_
    · have ev : ∀ᵐ q ∂cellMeasure, q ∈ angularCell := by
        rw [m]
        exact ae_restrict_mem k.isClosed.measurableSet
      filter_upwards [ev] with q hq
      exact (Real.norm_eq_abs _).trans_le (near z hz q hq).2.le
    · have e : δ * (cellMeasure.real univ + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
  simpa only [f,z₀,i.chart_zero (s := 19) (by norm_num)] using small

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
