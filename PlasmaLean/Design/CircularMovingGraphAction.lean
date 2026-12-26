/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSubspace

/-! # Differentiable response from stable projected multiplication and loads -/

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

theorem regular_response (cp : IsCompact L) (m : MemLp B 2 (volume.restrict (U ∩ L)))
    {work : X → (Space → Space) → ℝ} (r : Responds D U B work)
    (I : E →L[ℝ] ShapeCoefficient) (J : Z →L[ℝ] gradientSpace U)
    (inj : Function.Injective J) (sharp : ∀ z, SharpCoordinates i (J z))
    (mult : ∀ a z, ∃ w, J w = matrix U (I a) (J z))
    (load : ∀ a, ∃ w, J w = graphLoad cp m (I a))
    (off : ∀ a y, y ∉ L → I a y = 0)
    (A : X → E) (ca : ContDiffAt ℝ 1 A 0) (az : A 0 = 0)
    (eq : ∀ᶠ t in 𝓝 (0 : X), ∀ y,
      I (A t) y = ContinuousLinearMap.id ℝ Space - metric D t y) :
    RegularResponse D U B i := by
  obtain ⟨M,hm⟩ := Presented.action I J inj (matrixMap U) mult
  obtain ⟨b,hb⟩ := Presented.lift J inj ((graphLoad cp m).comp I) load
  have cm : ContDiffAt ℝ 1 (fun x => M (A x)) 0 := M.contDiff.contDiffAt.comp 0 ca
  have cb : ContDiffAt ℝ 1 (fun x => b (A x)) 0 := b.contDiff.contDiffAt.comp 0 ca
  obtain ⟨cv,ev,z,_⟩ := Neumann.solve_tangent (ContinuousLinearMap.id ℝ Z) cm cb
    (by simp [az]) (by simp [az])
  refine ⟨Z,inferInstance,inferInstance,inferInstance,J,_,sharp,cv,z,?_⟩
  obtain ⟨u,_,_,uniq,_⟩ := r
  filter_upwards [ev,eq,uniq] with x e hx unique v sol
  let y := Neumann.solve (ContinuousLinearMap.id ℝ Z) (fun p => M (A p)) (fun p => b (A p)) x
  have fixed : y = b (A x) + M (A x) y := (e y).mpr rfl
  have actual : WeakCorrection D U B x (J y) := by
    rw [weak_fixed D cp m (off (A x)) hx]
    exact (congrArg J fixed).trans ((map_add J _ _).trans
      (congrArg₂ (· + ·) (hb (A x)) (hm (A x) y)))
  exact ((unique.1 _).mp sol).trans ((unique.1 _).mp actual).symm

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
