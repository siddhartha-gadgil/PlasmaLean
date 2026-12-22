/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMagneticLift
public import PlasmaLean.Design.CircularWallClockTravel
public import PlasmaLean.Design.CircularWallSectionChart

/-! # Invariant launches on either transverse side of a magnetic clock face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

def flipRadial (k : ℝ) (x : Plane) : Plane := (x.1,k*x.2)

theorem flip_det (k : ℝ) (x : Plane) : (fderiv ℝ (flipRadial k) x).det = k := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_smul k)
  change HasFDerivAt (flipRadial k) _ x at h
  rw [h.fderiv,plane_det_formula]
  simp

theorem clock_lift {V : Set Space} (i : ClockFace) (pos : ∀ a t, 0 < i.R a t)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V) {k : ℝ} (nk : k ≠ 0) :
    let C := i.sectionChart ∘ flipRadial k
    ∃ (G : Plane → Plane) (r : ℝ), 0 < r ∧ AnalyticOnNhd ℝ G (flatBand r) ∧
      degree G ∧ (∀ t, G (t,0) = (t+2*π*i.ω,0)) ∧
      let ρ := sectionWeight C i.Y k
      AnalyticOnNhd ℝ ρ (flatBand r) ∧ (∀ x ∈ flatBand r, 0 < ρ x) ∧
      Function.Periodic ρ ((2*π,0):Plane) ∧
      (∀ x ∈ flatBand r, ρ (G x) * (fderiv ℝ G x).det = ρ x) ∧
      ∀ x ∈ flatBand r, Travels V i.Y (2*π) (C x) ∧ C (G x) = back i.Y (2*π) (C x) := by
  intro C
  have a (x) : AnalyticAt ℝ (flipRadial k) x :=
    analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)
  have e (t : ℝ) : C (t,0) = i.sectionPath t 0 := by
    simp [C,flipRadial,i.sectionChart_zero]
  have tr := i.section_travel pos vac sub
  apply magnetic_lift vac (fun x _ => (i.sectionChart_analytic _ trivial).comp (a x))
  · intro x
    change i.sectionChart (flipRadial k _) = i.sectionChart (flipRadial k _)
    rw [← i.sectionChart_period (flipRadial k x)]
    simp [flipRadial,Prod.mk_add_mk]
  · intro t
    have m (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det*M.det :=
      LinearMap.det_comp L.toLinearMap M.toLinearMap
    rw [fderiv_comp _ (i.sectionChart_analytic _ trivial).differentiableAt
      (a _).differentiableAt,m,flip_det,show flipRadial k (t,0) = (t,0) by simp [flipRadial],
      mul_left_comm,← sq]
    exact mul_pos (i.sectionChart_det t) (sq_pos_of_ne_zero nk)
  · intro t
    change Travels _ _ _ (C (t,0))
    rw [e]
    exact (tr t).1
  · intro t
    change back _ _ (C _) = C _
    rw [e,e]
    exact (tr t).2

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
