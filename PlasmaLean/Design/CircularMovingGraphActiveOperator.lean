/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveResponse
public import PlasmaLean.Design.CircularMovingGraphWeakOperator

/-! # Regular weak solutions for the entire incident space -/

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
variable {B V : Space → Space} {U : Set Space}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {i : CurvedFace} {e : Plane} {Ω : Set Space}



variable {C S : Set Space} {v : gradientSpace U} {P : Space → Space}


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]




variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]



variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem active_operator {P Q : AmbientShift} {V : Set Space}
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0)
    (cs : IsCompact S) (sub : S ⊆ interior K) (side : ∀ x ∈ S, Cone.Side U x)
    (cover : (U ∩ L) \ S ⊆ V) (fp : ∀ t x, x ∉ L → P.move t x = x)
    (fq : ∀ t x, x ∉ L → Q.move t x = x)
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (F : G → Space → Space)
    (reg : ∀ w, Reference19 (closure U) L (F w))
    (m : ∀ w, MemLp (F w) 2 (volume.restrict (U ∩ L)))
    (H : G →L[ℝ] ShellL2 U)
    {I : E →L[ℝ] ShapeCoefficient} (model : MatrixModel L V P Q E I)
    (rep : ∀ w, H w = (graphLoad_mem model.compact (m w)).toLp (L.indicator (F w)))
    (A : X → E) (ca : ContDiffAt ℝ 1 A 0) (az : A 0 = 0)
    (eq : ∀ᶠ t in 𝓝 (0 : X), ∀ y,
      I (A t) y = ContinuousLinearMap.id ℝ Space - metric D t y) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (J : W →L[ℝ] gradientSpace U) (v : X → G →L[ℝ] W),
      (∀ z, SharpCoordinates i (J z)) ∧ ContDiffAt ℝ 1 v 0 ∧ v 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:X), ∀ w u, WeakCorrection D U (F w) p u ↔ u = J (v p w) := by
  obtain ⟨R,a,off,id⟩ := supported_coefficients model.compact model.regular I model.range
  obtain ⟨W,_,_,_,J,inj,h⟩ := P.regular_presented mu inv Q inq cp
  have b (w) := (h (J w)).mpr ⟨w,rfl⟩
  have sharp : ∀ z, SharpCoordinates i (J z) := by
    intro w e T
    exact T.realize_half (by norm_num) mu inv inq hp hq (b w).2.1 (b w).2.2
  suffices sol : ∃ v : X → G →L[ℝ] W, ContDiffAt ℝ 1 v 0 ∧ v 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:X), ∀ w u, WeakCorrection D U (F w) p u ↔ u = J (v p w) by
    obtain ⟨v,cv,zv,hv⟩ := sol
    exact ⟨W,inferInstance,inferInstance,inferInstance,J,v,sharp,cv,zv,hv⟩
  refine weak_response_operator D model.compact F m H rep R J inj ?_ ?_ off A ca az ?_
  · intro y w
    exact (h _).mp ((b w).active_mul mu inv cp inq nz cs sub side model.compact model.regular
      cover fp fq (a y).1 (a y).2)
  · intro y w
    exact (h _).mp (regular_graphLoad mu inv cp inq nz model.compact model.compact (m w)
      (off y) (reg w) (fun x hx t => by rw [fp t x hx,off y x hx])
      (fun x hx t => by rw [fq t x hx,off y x hx]) (a y).1 (a y).2)
  filter_upwards [eq] with t et y
  have o (x) (hx : x ∉ L) : I (A t) x = 0 := by
    rw [et,metric_off D model.compact fix t x hx,sub_self]
  rw [id _ o,et]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
