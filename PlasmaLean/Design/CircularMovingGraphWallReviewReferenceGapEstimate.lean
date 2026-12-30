/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapFrame

/-! # Half-order compactness bound with fixed reference data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

open HalfAudit

/-- The physical field scale is included in both chart components. -/
theorem scaled (i : CurvedFace) {l : ℝ} (p : 0 < l) :
    ∃ B U V, BoundedFrame U V B ∧
      Projects i ((l • i.X) ∘ i.toTestFace.map) U ∧
      Projects i ((l • i.Y) ∘ i.toTestFace.map) V := by
  obtain ⟨U,V,cu,cv,u,v,n,per,_⟩ := i.frame
  have pr (t : Plane) (ht : t = (2*π,0) ∨ t = (0,2*π)) (q) :
      (l • U) (q+t) = (l • U) q ∧ (l • V) (q+t) = (l • V) q := by
    have d : ∀ z, Forms.torusMap i.R i.z (z + t) = Forms.torusMap i.R i.z z := by
      rcases ht with rfl|rfl
      · exact i.emb.periodicTorus.torusMap_add_θ
      · exact i.emb.periodicTorus.torusMap_add_φ
    obtain ⟨a,b⟩ := per t d (fun z => congrArg i.X (d z)) (fun z => congrArg i.Y (d z)) q
    simp only [Pi.smul_apply,a,b,and_self]
  have det (q) : InvariantGraph.area ((l • U) q) ((l • V) q) ≠ 0 := by
    rw [show InvariantGraph.area ((l • U) q) ((l • V) q) =
      l^2 * InvariantGraph.area (U q) (V q) from by simp [InvariantGraph.area]; ring]
    exact mul_ne_zero (pow_ne_zero _ p.ne') (n q)
  obtain ⟨B,b⟩ := bounded_frame (cu.contDiff.const_smul l) (cv.contDiff.const_smul l) pr det
  have proj (X : Space → Space) (W : Plane → Plane)
      (d : ∀ z, fderiv ℝ i.toTestFace.map z (W z) = (X ∘ i.toTestFace.map) z) :
      Projects i ((l • X) ∘ i.toTestFace.map) (l • W) := by
    intro q
    have a : ((l • X) ∘ i.toTestFace.map) q = l • ((X ∘ i.toTestFace.map) q) := rfl
    rw [a,← d,real_inner_smul_left,i.normal,mul_zero,zero_smul,sub_zero,Pi.smul_apply,map_smul]
  exact ⟨B,_,_,b,proj i.X U u,proj i.Y V v⟩

theorem estimate {i : CurvedFace} {N : Set Space} {l : ℝ} (p : 0 < l)
    (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N) (E D : ℝ) :
    ∃ M : ℝ, ∀ (Ω₁ Ω₂ : Set Space) (Q₁ Q₂ : Space → Space) (f : Label), Square f →
        Balance i N Ω₁ f ((l • i.X) ∘ i.toTestFace.map) Q₁ (-1) →
        Balance i N Ω₂ f ((l • i.Y) ∘ i.toTestFace.map) Q₂ 1 →
        Load.energy Ω₁ Q₁ + Load.energy Ω₂ Q₂ ≤ E → weightedRow i f f ≤ D →
        Estimate f M := by
  obtain ⟨B,U,V,b,pu,pv⟩ := scaled i p
  obtain ⟨K,k,_,c⟩ := HalfAudit.surface i B
  obtain ⟨C,_,_,d⟩ := c N op sub
  refine ⟨K*C^2*E + K*D,?_⟩
  intro Ω₁ Ω₂ Q₁ Q₂ f h x y a r
  apply (d Ω₁ Ω₂ Q₁ Q₂ _ _ U V f b h (i.ax.continuous.const_smul l)
    (i.ay.continuous.const_smul l) pu pv x y).weaken
  exact add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) (mul_le_mul_of_nonneg_left r k.le)

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
