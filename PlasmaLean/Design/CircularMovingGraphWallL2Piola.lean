/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Chart

/-! # Pullback of independent physical traces in a twice differentiable chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {X Y Z : Space → Space}
    {K U V D W : Set Space} {l μ p q δ H : ℝ} {f g : Label} {E : ℝ}

theorem piola_smooth (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) {A : Map3} (ca : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (piolaTrace Ψ i A) :=
  (jacobian_smooth i c iv).smul (((inverse_smooth c iv).comp i.ak.contDiff).clm_apply ca)

theorem period (i : CurvedFace) (d : Plane) (hd : d = (2*π,0) ∨ d = (0,2*π)) :
    ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q := by
  rintro ⟨x,y⟩
  rcases hd with rfl|rfl
  · simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y)
  · simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y)

theorem piola_periodic (i : CurvedFace) (Ψ : Space ≃ₜ Space) (X : Space → Space)
    (d : Plane) (hd : d = (2*π,0) ∨ d = (0,2*π)) (q : Plane) :
    piolaTrace Ψ i (X ∘ movedPoint Ψ i) (q+d) = piolaTrace Ψ i (X ∘ movedPoint Ψ i) q := by
  have eq : ∀ q, movedPoint Ψ i (q+d) = movedPoint Ψ i q :=
    fun z => congrArg Ψ (period i d hd z)
  rw [piolaTrace,piolaTrace,Function.comp_apply,Function.comp_apply,
    jac_per eq,period i d hd,eq]

theorem piola_tangent (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) {A : Map3}
    (tan : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = A q) (q : Plane) :
    ∃ v, fderiv ℝ i.toTestFace.map q v = piolaTrace Ψ i A q := by
  obtain ⟨u,hu⟩ := tan q
  refine ⟨faceJac (movedPoint Ψ i) q • u,?_⟩
  rw [map_smul,piolaTrace,← hu,moved_d i c,ContinuousLinearMap.comp_apply,
    (iv _).inverse_apply_self]

theorem frame (i : CurvedFace) (c : ContDiff ℝ 2 Ψ)
    (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (cx : ContDiff ℝ 1 (X ∘ movedPoint Ψ i)) (cy : ContDiff ℝ 1 (Y ∘ movedPoint Ψ i))
    (tx : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = X (movedPoint Ψ i q))
    (ty : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = Y (movedPoint Ψ i q))
    (ind : ∀ q (a : Plane),
      a.1 • X (movedPoint Ψ i q) + a.2 • Y (movedPoint Ψ i q) = 0 → a = 0) :
    Frame i (piolaTrace Ψ i (X ∘ movedPoint Ψ i)) (piolaTrace Ψ i (Y ∘ movedPoint Ψ i)) := by
  refine ⟨piola_smooth i c iv cx,piola_smooth i c iv cy,
    piola_tangent i c iv tx,piola_tangent i c iv ty,
    fun d hd q => ⟨piola_periodic i Ψ X d hd q,piola_periodic i Ψ Y d hd q⟩,?_⟩
  intro q a ha
  apply ind q a
  rw [piolaTrace,piolaTrace,Function.comp_apply,Function.comp_apply,
    smul_comm a.1,smul_comm a.2,← smul_add,smul_eq_zero,
    or_iff_right (jacobian_pos i c iv q).ne',← map_smul,← map_smul,← map_add] at ha
  exact (iv _).inverse.injective (ha.trans (map_zero _).symm)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
