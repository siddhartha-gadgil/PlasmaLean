/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCuts
public import PlasmaLean.Design.CircularWallCollapse

/-! # Reduction of a closed pairing to the inner surface -/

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

def Angles {E : Type*} (u : BoxPoint → E) :=
  (∀ s a v, u (s,a+2*π,v)=u (s,a,v)) ∧ (∀ s a v, u (s,a,v+2*π)=u (s,a,v))

structure BoxFlux (h : ℝ) (W : BoxPoint → BoxPoint) : Prop where
  cw : ContinuousOn W (cutBox h)
  test : ∀ u : BoxPoint → ℝ, Angles u → (∀ x ∈ cutBox h, ContDiffAt ℝ 1 u x) →
    (∫ x in cutBox h, fderiv ℝ u x (W x)) = 0

structure Joins (h : ℝ) (Ω : Set Space) (A P : BoxPoint → Space) : Prop where
  ca : ∀ x ∈ cutBox h, ContDiffAt ℝ 1 A x
  cp : ∀ x ∈ cutBox h, ContDiffAt ℝ 1 P x
  pa : Angles A
  pp : Angles P
  mem : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cutBox h, collapse A (P-A) t x ∈ Ω

def chartPair (h : ℝ) (Y : Space → Space) (P : BoxPoint → Space) (W : BoxPoint → BoxPoint) :=
  ∫ x in cutBox h, inner ℝ (Y (P x)) (fderiv ℝ P x (W x))

theorem retract_pair {h : ℝ} {Ω : Set Space} {Y : Space → Space}
    {A P : BoxPoint → Space} {W : BoxPoint → BoxPoint}
    (vac : VacuumField Ω Y) (j : Joins h Ω A P) (w : BoxFlux h W) :
    chartPair h Y P W = chartPair h Y A W := by
  let D := P-A
  have cd (x) (hx : x ∈ cutBox h) : ContDiffAt ℝ 1 D x := (j.cp x hx).sub (j.ca x hx)
  let F := fun t x => inner ℝ (Y (collapse A D t x))
    (fderiv ℝ A x (W x) + t • fderiv ℝ D x (W x))
  let G := fun t x => fderiv ℝ (collapsePotential Y A D t) x (W x)
  have c := compact_cutBox h
  have : IsFiniteMeasure (volume.restrict (cutBox h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact c.measure_lt_top⟩
  have z (t) (ht : t ∈ Icc (0:ℝ) 1) : (∫ x in cutBox h, G t x) = 0 := by
    refine w.test _ ?_ (fun x hx => collapse_reg vac (j.ca x hx) (cd x hx) (j.mem t ht x hx))
    constructor <;> intros <;> simp only [collapsePotential,collapse,D,Pi.sub_apply,
      j.pa.1,j.pa.2,j.pp.1,j.pp.2]
  have init : F 0 = fun x => inner ℝ (Y (A x)) (fderiv ℝ A x (W x)) := by
    ext; simp [F,collapse]
  have cy : ContinuousOn (Y ∘ A) (cutBox h) :=
    vac.contDiffOn.continuousOn.comp (fun x hx => (j.ca x hx).continuousAt.continuousWithinAt)
      (fun x hx => by simpa [collapse] using j.mem 0 (left_mem_Icc.mpr zero_le_one) x hx)
  have da : ContinuousOn (fderiv ℝ A) (cutBox h) :=
    fun x hx => ((j.ca x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have i : IntegrableOn (F 0) (cutBox h) := by
    rw [init]
    exact (cy.inner (𝕜 := ℝ) (da.clm_apply w.cw)).integrableOn_compact c
  obtain ⟨_,eq⟩ := weak_transport (F := F) (G := G) c (ae_restrict_mem c.measurableSet)
    (collapse_cont vac j.ca cd j.mem w.cw)
    (fun x hx t ht => collapse_deriv vac ((j.ca x hx).differentiableAt one_ne_zero)
      ((cd x hx).differentiableAt one_ne_zero) (j.mem t ht x hx) (W x)) z i
  rw [init] at eq
  refine (setIntegral_congr_fun c.measurableSet ?_).trans eq
  intro x hx
  simp [F,collapse,D,fderiv_sub ((j.cp x hx).differentiableAt one_ne_zero)
    ((j.ca x hx).differentiableAt one_ne_zero)]

end Persist

end PlasmaLean.Circular.Construction.Flow
