/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetCorrectionTwo

/-! # A compact extension with harmonic second Laplacian jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open Metric
open scoped ContDiff


open scoped RealInnerProductSpace



/-- Prescribe both scalar traces while annihilating the Laplacian and its full
first and second derivatives on the face. The extension has compact support away from the obstacle. -/
theorem harmonic_trace_two (i : CurvedFace) {a b : Plane → ℝ}
    (ca : ContDiff ℝ 8 a) (cb : ContDiff ℝ 8 b)
    (pa : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → a p = a q)
    (pb : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → b p = b q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ v : Space → ℝ, ContDiff ℝ 4 v ∧ HasCompactSupport v ∧ Disjoint K (tsupport v) ∧
      ∀ q, v (i.toTestFace.map q) = a q ∧
        ⟪gradient v (i.toTestFace.map q),i.N q⟫ = b q ∧
        fieldDiv (gradient v) (i.toTestFace.map q) = 0 ∧
        fderiv ℝ (fieldDiv (gradient v)) (i.toTestFace.map q) = 0 ∧
        fderiv ℝ (fderiv ℝ (fieldDiv (gradient v))) (i.toTestFace.map q) = 0 := by
  obtain ⟨u,cu,ku,du,eu⟩ := i.normal_trace ca cb pa pb ck off
  obtain ⟨d,cd,kd,dd,ed⟩ := i.signed_defining ck off
  obtain ⟨v,cv,ev,lv⟩ := GraphJet.correct_two cu cd
  have sub : tsupport v ⊆ tsupport u ∪ tsupport d := by
    refine closure_minimal ?_ ((isClosed_tsupport u).union (isClosed_tsupport d))
    intro x hx
    by_contra h
    obtain ⟨a0,d0⟩ := not_or.mp h
    exact hx ((ev x (image_eq_zero_of_notMem_tsupport d0)).1.trans
      (image_eq_zero_of_notMem_tsupport a0))
  refine ⟨v,cv,(ku.union kd).of_isClosed_subset (isClosed_tsupport _) sub,
    Disjoint.mono_right sub (disjoint_union_right.mpr ⟨du,dd⟩),fun q => ?_⟩
  obtain ⟨z,n⟩ := ed q
  obtain ⟨e,g⟩ := ev _ z
  have h := lv _ z (by rw [n,i.unit])
  exact ⟨e.trans (eu q).1,by rw [g,(eu q).2],h.zero,h.first,h.second⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
