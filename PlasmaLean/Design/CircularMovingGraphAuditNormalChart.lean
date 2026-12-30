/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditNormalBand
public import PlasmaLean.Design.CircularMovingGraphRebuild

/-! # Differentiable spectral tangent frames for normal charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton


namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

theorem CurvedFace.normalChart_component (i : CurvedFace) (j : Fin 3) :
    ∃ T : ScalarModes → ScalarModes, ContDiff ℝ 1 T ∧
      ∀ x q, synthesis 19 (T x) q = i.normalChart (synthesis 19 x) q j := by
  let f := fun q => i.toTestFace.map q j
  let g := fun q => i.N q j
  have c : ContDiff ℝ ∞ f :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp i.ak.contDiff
  have p : Periodic f := by
    constructor
    · intro a b
      have r : i.toTestFace.map (a+2*π,b) = i.toTestFace.map (a,b) := by
        simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (a,b)
      simp [f,r]
    · intro a b
      have r : i.toTestFace.map (a,b+2*π) = i.toTestFace.map (a,b) := by
        simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (a,b)
      simp [f,r]
  have d : ContDiff ℝ ∞ g :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp i.normal_analytic.contDiff
  have r : Periodic g := by
    constructor <;> intro a b <;> simp [g,i.normalA,i.normalB]
  have hs : 4 ≤ (19 : ℕ) := by norm_num
  obtain ⟨y,hy⟩ := synthesis_inversion hs c.continuous p (realLoad_summable 19 c p)
  obtain ⟨z,hz⟩ := synthesis_inversion hs d.continuous r (realLoad_summable 19 d r)
  refine ⟨fun x => y + spectral_mul hs x z,contDiff_const.add
    ((spectral_mul hs).contDiff.clm_apply contDiff_const),fun x q => ?_⟩
  rw [← evaluate_apply hs,map_add,spectral_mul_apply,evaluate_apply,evaluate_apply,
    evaluate_apply,hy,hz]
  rfl

/-- Both angular derivatives of the moving chart vary differentiably
as order-eighteen vector traces. -/
theorem CurvedFace.normalChart_tangent (i : CurvedFace) (e : Plane) :
    ∃ T : ScalarModes → VectorModes, ContDiff ℝ 1 T ∧
      ∀ x q, vectorEval (s := 18) (by norm_num) q (T x) =
        fderiv ℝ (i.normalChart (synthesis 19 x)) q e := by
  choose F c a using i.normalChart_component
  refine ⟨fun x j => angularDerivative e (F j x),
    contDiff_pi.mpr (fun j => (angularDerivative e).contDiff.comp (c j)),?_⟩
  intro x q
  have cg : ContDiff ℝ 1 (synthesis 19 x) := synthesis_smooth (m := 1) (by norm_num) x
  have ch : ContDiff ℝ 1 (i.normalChart (synthesis 19 x)) :=
    i.ak.contDiff.add (cg.smul i.normal_analytic.contDiff)
  ext j
  let P := (EuclideanSpace.proj (𝕜 := ℝ) j : Space →L[ℝ] ℝ)
  have b : synthesis (18+1) (F j x) = P ∘ i.normalChart (synthesis 19 x) := funext (a j x)
  change evaluate (s := 18) (by norm_num) q (angularDerivative e (F j x)) = _
  rw [angularDerivative_apply (s := 18) (by norm_num),b,
    (P.hasFDerivAt.comp q (ch.differentiable one_ne_zero q).hasFDerivAt).fderiv]
  rfl

end Persist
end PlasmaLean.Circular.Construction.Flow
