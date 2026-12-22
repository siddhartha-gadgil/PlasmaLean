/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOuterShellEndpoints

/-! # Two scales of control for a moving neighboring boundary -/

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

namespace ClockFace

abbrev Loss := (ℝ → Plane → ℂ) → ℝ

def PerturbedTest (i : ClockFace) (T : FaceTest) (C E r a : ℝ) (b : Loss) :=
  ∀ U, (∀ z, fderiv ℝ i.toTestFace.map z (U z) = i.Y (i.toTestFace.map z)) →
    ∀ F : ℝ → Plane → ℂ, AnalyticOnNhd ℝ (Function.uncurry F) univ →
    (∀ t, FacePeriodic (F t)) →
    ‖T (faceDir U (F 0))‖^2 ≤ C * (E * (∫ t in (0:ℝ)..r, cylinderFirst F t)) + b F * a

structure Twin (i : ClockFace) (T : FaceTest) (C B E D s h r a : ℝ) (b : Loss) : Prop where
  mass : HasSum (fun k => ‖i.modes T k‖^2) D
  dual : ∀ φ, Continuous φ → ‖weightTest T i.speed φ‖^2 ≤ D*faceCost φ
  inside : PhysicalTest T i.toTestFace.map (i.X ∘ i.toTestFace.map) C E 0 s
  localTest : PhysicalTest T i.toTestFace.map (i.Y ∘ i.toTestFace.map) B E 0 h
  full : i.PerturbedTest T C E r a b

theorem Twin.coarse {i : ClockFace} {T : FaceTest} {C B E D s h r a : ℝ} {b : Loss}
    (p : i.Twin T C B E D s h r a b) (ps : 0 < s) (ph : 0 < h) (pe : 0 ≤ E) :
    i.Tests T (max C B) E D 0 h := by
  have aux {K X : Map3} {L t : ℝ} (test : PhysicalTest T K X L E 0 t)
      (pt : 0 < t) (le : L ≤ max C B) : PhysicalTest T K X (max C B) E 0 t := by
    intro U du F af per
    apply (test U du F af per).trans
    rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right le (mul_nonneg pe (bulk_first_le af.contDiff pt.le).1)
  exact ⟨p.mass,p.dual,Or.inr ⟨s,ps,aux p.inside ps (le_max_left _ _)⟩,
    aux p.localTest ph (le_max_right _ _)⟩

end ClockFace

end Persist

end PlasmaLean.Circular.Construction.Flow
