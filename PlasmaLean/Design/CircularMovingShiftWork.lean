/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShiftDomains

/-! # Surface work under an ambient angular shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
open Filter Topology


open Set Fields Real CoilControl CoilControl.SmoothBoundary
open scoped ContDiff RealInnerProductSpace

private theorem periodic_integral {f : ℝ → ℝ} (p : Function.Periodic f (2*π)) (a : ℝ) :
    (∫ x in (0:ℝ)..2*π, f (x+a)) = ∫ x in (0:ℝ)..2*π, f x := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
    p.intervalIntegral_add_eq _ 0,zero_add]

/-- A change of origin does not change the integral over a whole angular cell. -/
theorem cell_shift {f : Plane → ℝ} (pf : Periodic f) (a : Plane) :
    SmoothBoundary.cell (fun q => f (q+a)) = SmoothBoundary.cell f := by
  let g := fun x => ∫ y in (0:ℝ)..2*π, f (x,y)
  have pg : Function.Periodic g (2*π) := by
    intro x
    simp only [g,pf.first]
  have eq (x : ℝ) : (∫ y in (0:ℝ)..2*π, f ((x,y)+a)) = g (x+a.1) :=
    periodic_integral (f := fun y => f (x+a.1,y)) (pf.second _) a.2
  unfold SmoothBoundary.cell
  simp_rw [eq]
  exact periodic_integral pg a.1

/-- The pulled-back boundary vector, including the ratio of the surface densities. -/
def shiftField (P : AmbientShift) (i : CurvedFace) (e : Plane) (B : Space → Space)
    (t : ℝ) (q : Plane) : Space :=
  (i.area (q+t • e) / i.area q) •
    fderiv ℝ (P.move (-t)) (i.toTestFace.map (q+t • e)) (B (i.toTestFace.map (q+t • e)))

/-- Surface density evaluated using an arbitrary angular preimage. -/
def ambientArea (i : CurvedFace) (x : Space) :=
  i.area (Function.invFun i.toTestFace.map x)

private theorem ambientArea_eq (i : CurvedFace) (q) :
    ambientArea i (i.toTestFace.map q) = i.area q :=
  i.descends i.area_periodic.first i.area_periodic.second _ _
    (Function.invFun_eq (mem_range_self _))

/-- An ambient representative, used only along the interface. -/
def transported (P : AmbientShift) (i : CurvedFace) (B : Space → Space)
    (t : ℝ) (x : Space) : Space :=
  (ambientArea i (P.move t x) / ambientArea i x) •
    fderiv ℝ (P.move (-t)) (P.move t x) (B (P.move t x))

variable {P : AmbientShift} {i : CurvedFace} {e : Plane}

theorem Translates.transported_eq (shift : P.Translates i e) (B : Space → Space)
    (t : ℝ) (q : Plane) :
    P.transported i B t (i.toTestFace.map q) = P.shiftField i e B t q := by
  simp only [transported,shift t,ambientArea_eq,shiftField]

private theorem pull_pair (P : AmbientShift) (t : ℝ) (x v : Space)
    {u : Space → ℝ} (du : Differentiable ℝ u) :
    ⟪gradient (u ∘ P.move t) x, fderiv ℝ (P.move (-t)) (P.move t x) v⟫ =
      ⟪gradient u (P.move t x),v⟫ := by
  have d (s : ℝ) := (P.regular s).differentiable (by simp)
  have inv : P.move t ∘ P.move (-t) = id := by
    funext z
    simp only [Function.comp_apply,← P.add,add_neg_cancel,P.zero,id_eq]
  have eq := fderiv_comp (P.move t x) (d t (P.move (-t) (P.move t x))) (d (-t) _)
  rw [inv,fderiv_id,P.inverse] at eq
  rw [inner_gradient_left,inner_gradient_left,fderiv_comp x (du _) (d t _),
    ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ u (P.move t x)) (DFunLike.congr_fun eq.symm v)

/-- Translate a height in the opposite direction to the ambient change of variables.
The inverse derivative cancels the derivative in the pulled-back gradient. -/
theorem Translates.shapeWork_shift (shift : P.Translates i e) (t : ℝ)
    {B Bt : Space → Space} {h : AnglePoint → ℝ} {u : Space → ℝ}
    (ph : Periodic h) (du : Differentiable ℝ u)
    (tr : ∀ q, Bt (i.toTestFace.map q) = P.shiftField i e B t q) :
    shapeWork i B (fun q => h (q - t • e)) (gradient u) =
      shapeWork i Bt h (gradient (u ∘ P.move t)) := by
  let F := fun q => i.area q * h (q - t • e) *
    ⟪gradient u (i.toTestFace.map q),B (i.toTestFace.map q)⟫
  have pf : Periodic F := by
    have eq (d : Plane) (p : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
        (r : ∀ q, h (q+d) = h q) (q : Plane) : F (q+d) = F q := by
      have a : i.area (q+d) = i.area q := jac_per p q
      simp only [F,a,p,show q+d-t • e = q-t • e+d by abel,r]
    constructor
    · intro x y
      simpa using eq (2*π,0) i.emb.periodicTorus.torusMap_add_θ
        (fun ⟨a,b⟩ => by simpa using ph.first a b) (x,y)
    · intro x y
      simpa using eq (0,2*π) i.emb.periodicTorus.torusMap_add_φ
        (fun ⟨a,b⟩ => by simpa using ph.second a b) (x,y)
  unfold shapeWork
  rw [← cell_shift pf (t • e)]
  congr 1
  funext q
  simp only [F,add_sub_cancel_right,tr,shiftField,real_inner_smul_right,
    ← shift t q,pull_pair P t _ _ du]
  have p : 0 < i.area q := jac_positive i.toClockFace q
  field_simp

/-- The canonical ambient representative satisfies the work identity. -/
theorem Translates.shapeWork_transport (shift : P.Translates i e) (t : ℝ)
    (B : Space → Space) {h : AnglePoint → ℝ} {u : Space → ℝ}
    (ph : Periodic h) (du : Differentiable ℝ u) :
    shapeWork i B (fun q => h (q - t • e)) (gradient u) =
      shapeWork i (P.transported i B t) h (gradient (u ∘ P.move t)) :=
  shift.shapeWork_shift t ph du (shift.transported_eq B t)

end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
