/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSmall

/-! # Closed tests of tangential errors on a fixed face -/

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

variable {i : CurvedFace} {D : Set Space}

/-- Surface density belongs to V, so this also describes pulled-back fluxes. -/
def loadWork (i : CurvedFace) (f : Plane → ℝ) (V : Plane → Space)
    (A : Space → Space) : ℝ :=
  ∫ q, f q * ⟪V q,A (i.toTestFace.map q)⟫ ∂cellMeasure

theorem SmallTangential.cont {V : Plane → Space} {M : ℝ} (h : i.SmallTangential V M) :
    Continuous V := by
  obtain ⟨r,c,e⟩ := h
  have a : Continuous i.area := jac_cont i.toClockFace
  have b (k : Fin 3) : Continuous (fun q => r k q • cross (i.N q) (coordVec k)) :=
    (c k).smooth.continuous.smul
      ((crossBilinear.continuous.comp i.cn).clm_apply continuous_const)
  rw [funext e]
  exact ((a.pow 2).mul i.an.continuous).smul (((b 0).add (b 1)).add (b 2))

private theorem work_components {V : Plane → Space} {f : Plane → ℝ} {A : Space → Space}
    {r : Fin 3 → Plane → ℝ} (c : ∀ k, Continuous (r k)) (cf : Continuous f)
    (ca : Continuous (A ∘ i.toTestFace.map))
    (h : ∀ q, V q = (i.area q^2 * i.speed q) •
      (r 0 q • cross (i.N q) (coordVec 0) + r 1 q • cross (i.N q) (coordVec 1) +
        r 2 q • cross (i.N q) (coordVec 2))) :
    i.loadWork f V A = i.componentPair f (r 0) (coordVec 0) A +
      i.componentPair f (r 1) (coordVec 1) A + i.componentPair f (r 2) (coordVec 2) A := by
  let G := fun (k : Fin 3) (q : Plane) => i.area q * f q * i.speed q *
    (i.area q * r k q * ⟪cross (i.N q) (coordVec k),A (i.toTestFace.map q)⟫)
  have a : Continuous i.area := jac_cont i.toClockFace
  have b (k) : Continuous (G k) := ((a.mul cf).mul i.an.continuous).mul
    ((a.mul (c k)).mul
      (((crossBilinear.continuous.comp i.cn).clm_apply continuous_const).inner ca))
  unfold loadWork componentPair
  erw [cell_eq (b 0),cell_eq (b 1),cell_eq (b 2),
    ← integral_add (cell_integrable (b 0)) (cell_integrable (b 1)),
    ← integral_add ((cell_integrable (b 0)).add (cell_integrable (b 1))) (cell_integrable (b 2))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [h,real_inner_smul_left,inner_add_left,G,Pi.add_apply]
  ring

theorem LoadStokes.work (h : i.LoadStokes D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Space → Space}, ClosedTest (closure D) A →
      Continuous (A ∘ i.toTestFace.map) →
      ∀ {f : Plane → ℝ} {V : Plane → Space} {M : ℝ},
        ContDiff ℝ 1 f → Periodic f → i.SmallTangential V M →
        i.loadWork f V A ^ 2 ≤ C*M^2*i.loadHalf f * ∫ x in D, ‖A x‖^2 := by
  obtain ⟨C,p,g⟩ := h.component
  refine ⟨9*C,by positivity,?_⟩
  rintro A test ca f V M cf pf ⟨r,c,h⟩
  rw [work_components (fun k => (c k).smooth.continuous) cf.continuous ca h]
  have q (k) := g A test ca f (r k) M cf pf (c k) (coordVec k) (by simp [coordVec])
  let d := fun k => i.componentPair f (r k) (coordVec k) A
  nlinarith only [q 0,q 1,q 2,sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 1-d 2)]

theorem loadWork_sub {f : Plane → ℝ} {V W : Plane → Space} {A : Space → Space}
    (cf : Continuous f) (cv : Continuous V) (cw : Continuous W)
    (ca : Continuous (A ∘ i.toTestFace.map)) :
    i.loadWork f (V-W) A = i.loadWork f V A - i.loadWork f W A := by
  unfold loadWork
  erw [← integral_sub (cell_integrable (cf.mul (cv.inner ca))) (cell_integrable (cf.mul (cw.inner ca)))]
  simp [inner_sub_left,mul_sub]

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
