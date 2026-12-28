/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellPrimitive

/-! # Both Gauss constraints in one dimension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Planar.Line
open scoped RealInnerProductSpace

variable {T D : ℝ} {φ a b : ℝ → ℝ → ℝ}
    {W : ℝ → Space} {J : ℝ × ℝ → Space}

def Divergence (T : ℝ) (X : ℝ × ℝ → Space) (ρ : ℝ × ℝ → ℝ) :=
  ∀ φ a b, Partials φ a b → Window T φ → ContDiff ℝ 1 (Function.uncurry b) →
    Balance T (fun z => b z.1 z.2 * X z 2 + φ z.1 z.2 * ρ z) 0

/-- Signed continuity and the longitudinal evolution imply Gauss' law
without a charge trace at the upper face. -/
theorem charge {ρ : ℝ × ℝ → ℝ} (p : 0 ≤ T) (W : ℝ → Space)
    (j : Line.Current J) (law : ChargeLaw T ρ (fun z => J z 2)) :
    Divergence T (electric W J) ρ := by
  intro φ a b h k c
  have g := tail_partials T h
  have v := law (tail T φ) φ (tail T b) g.deriv g.ca g.cb (tail_zero T φ) (tail_window k)
  have u : Balance T (fun z => ρ z * φ z.1 z.2 + J z 2 * tail T b z.1 z.2) 0 :=
    ⟨v.1,integrable_zero _ _ _,v.2.trans (integral_zero _ _).symm⟩
  have y := two_faces 0 p (I := 0) ⟨measurable_const,0,by simp⟩ (j 2)
    (tail_partials T (partials_of_test c)) (tail_window (spatial_window h k))
  refine (u.add y).replace ?_ ?_
  · intro z
    rw [(modes W J z).2.2.2.2.1,pulse,Line.normal]
    ring
  · intro x
    simp [tail_zero]

theorem magnetic (T : ℝ) (W : ℝ → Space) (J : ℝ × ℝ → Space) :
    Divergence T (Line.magnetic W J) 0 := by
  intro φ a b _ _ _
  have k : Balance T 0 0 := ⟨integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  exact k.replace (fun z => by rw [(modes W J z).2.2.2.2.2]; simp) (fun _ => rfl)

structure LineLaws (T : ℝ) (X Y J : ℝ × ℝ → Space)
    (ρ : ℝ × ℝ → ℝ) (W : ℝ → Space) : Prop where
  ampere : Evolves T X Y J 0
  faraday : Evolves T Y (-X) 0 W
  charge : Divergence T X ρ
  magnetic : Divergence T Y 0

theorem line_laws {ρ : ℝ × ℝ → ℝ} (p : 0 ≤ T) (w : Line.Incident W D)
    (tangent : ∀ x, W x 2 = 0) (j : Line.Current J)
    (law : ChargeLaw T ρ (fun z => J z 2)) :
    LineLaws T (electric W J) (Line.magnetic W J) J ρ W :=
  ⟨ampere p w j,faraday p w j tangent,charge p W j law,magnetic T W J⟩


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
