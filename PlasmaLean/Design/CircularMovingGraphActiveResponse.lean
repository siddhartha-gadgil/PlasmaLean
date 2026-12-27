/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSupported
public import PlasmaLean.Design.CircularMovingOrbitActiveCollar
public import PlasmaLean.Design.CircularMovingOrbitActiveLoad
public import PlasmaLean.Design.CircularMovingOrbitMatrixModel

/-! # The regular gradient solution for an active metric perturbation -/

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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



theorem active_response {P Q : AmbientShift} {V : Set Space}
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0)
    (cs : IsCompact S) (sub : S ⊆ interior K) (side : ∀ x ∈ S, Cone.Side U x)
    (cover : (U ∩ L) \ S ⊆ V) (fp : ∀ t x, x ∉ L → P.move t x = x)
    (fq : ∀ t x, x ∉ L → Q.move t x = x)
    (fix : ∀ t x, x ∉ L → D t x = 0)
    {work : X → (Space → Space) → ℝ} (r : Responds D U B work)
    (reg : Reference19 (closure U) L B) (m : MemLp B 2 (volume.restrict (U ∩ L)))
    {I : E →L[ℝ] ShapeCoefficient} (model : MatrixModel L V P Q E I)
    (A : X → E) (ca : ContDiffAt ℝ 1 A 0) (az : A 0 = 0)
    (eq : ∀ᶠ t in 𝓝 (0 : X), ∀ y,
      I (A t) y = ContinuousLinearMap.id ℝ Space - metric D t y) :
    RegularResponse D U B i := by
  obtain ⟨R,a,off,id⟩ := supported_coefficients model.compact model.regular I model.range
  obtain ⟨W,_,_,_,J,inj,h⟩ := P.regular_presented mu inv Q inq cp
  have b (w) := (h (J w)).mpr ⟨w,rfl⟩
  refine regular_response D model.compact m r R J inj ?_ ?_ ?_ off A ca az ?_
  · intro w e T
    exact T.realize_half (by norm_num) mu inv inq hp hq (b w).2.1 (b w).2.2
  · intro y w
    exact (h _).mp ((b w).active_mul mu inv cp inq nz cs sub side model.compact model.regular
      cover fp fq (a y).1 (a y).2)
  · intro y
    exact (h _).mp (regular_graphLoad mu inv cp inq nz model.compact model.compact m
      (off y) reg (fun x hx t => by rw [fp t x hx,off y x hx])
      (fun x hx t => by rw [fq t x hx,off y x hx]) (a y).1 (a y).2)
  filter_upwards [eq] with t et y
  have o (x) (hx : x ∉ L) : I (A t) x = 0 := by
    rw [et,metric_off D model.compact fix t x hx,sub_self]
  rw [id _ o,et]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
