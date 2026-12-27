/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadSurface
public import PlasmaLean.Design.CircularWallLoadStokes
public import PlasmaLean.Design.CircularMovingWeakCrossUniform

/-! # The half-order cost of a change in tangential trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace CurvedFace

def loadHalf (i : CurvedFace) (f : Plane → ℝ) : ℝ :=
  halfCost (i.coefficients (i.density (i.loadNormalSpeed f)))

theorem loadHalf_nonneg (i : CurvedFace) (f : Plane → ℝ) : 0 ≤ i.loadHalf f :=
  tsum_nonneg fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)

def componentPair (i : CurvedFace) (f r : Plane → ℝ) (e : Space) (A : Space → Space) : ℝ :=
  SmoothBoundary.cell (fun q => i.area q * f q * i.speed q *
    (i.area q * r q * ⟪cross (i.N q) e,A (i.toTestFace.map q)⟫))

/-- Both the value and the first derivative must be small, while
the lift needs two derivatives to exist. -/
structure SmallLabel (r : Plane → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 r
  per : Periodic r
  small : ∀ q ∈ angularCell, ‖r q‖ ≤ M ∧ ‖fderiv ℝ r q‖ ≤ M

variable {i : CurvedFace} {D : Set Space}

def SmallTangential (i : CurvedFace) (W : Plane → Space) (M : ℝ) : Prop :=
  ∃ r : Fin 3 → Plane → ℝ, (∀ k, SmallLabel (r k) M) ∧
    ∀ q, W q = (i.area q ^ 2 * i.speed q) •
      (r 0 q • cross (i.N q) (coordVec 0) + r 1 q • cross (i.N q) (coordVec 1) +
        r 2 q • cross (i.N q) (coordVec 2))

theorem LoadStokes.component (h : i.LoadStokes D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Space → Space), ClosedTest (closure D) A →
      Continuous (A ∘ i.toTestFace.map) →
      ∀ (f r : Plane → ℝ) (M : ℝ), ContDiff ℝ 1 f → Periodic f → SmallLabel r M →
      ∀ e : Space, ‖e‖ = 1 →
        i.componentPair f r e A ^ 2 ≤ C*M^2*i.loadHalf f * ∫ x in D, ‖A x‖^2 := by
  obtain ⟨K,ck,off,test⟩ := h
  obtain ⟨C,pc,lift⟩ := i.uniform_fourier_cutoff ck off
  refine ⟨2*C+1,by positivity,?_⟩
  intro A cl ca f r M cf pf small e he
  let w := fun q => i.area q * f q * i.speed q
  let a := loadCoeff w
  let g := fun q => i.area q * r q * ⟪cross (i.N q) e,A (i.toTestFace.map q)⟫
  have cg : Continuous g := ((jac_cont i.toClockFace).mul small.smooth.continuous).mul
    (((crossBilinear.continuous.comp i.cn).clm_apply (continuous_const (y := e))).inner ca)
  obtain ⟨mass,lim⟩ := i.loadFourier cf pf
  apply le_of_tendsto ((lim g cg).pow 2)
  refine Eventually.of_forall fun S => ?_
  obtain ⟨u,cu,ku,zu,eu,b⟩ := lift S a r M small.smooth small.per small.small
  have eq : (fun q => (facePoly S a q).re * g q) = fun q =>
      i.area q * u (i.toTestFace.map q) * ⟪cross (i.N q) e,A (i.toTestFace.map q)⟫ := by
    funext q
    rw [eu]
    unfold g
    ring
  rw [show loadCoeff _ = a from rfl,eq]
  apply (test A cl u cu ku zu e he).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  apply b.trans
  calc
    _ ≤ C*M^2*(2*i.loadHalf f) :=
      mul_le_mul_of_nonneg_left (mass S) (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg M) (i.loadHalf_nonneg f)]

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
