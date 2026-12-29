/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticJacobi

/-! # Pressure through second order for a general launch gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {R : ℝ → Space ≃ₜ Space} {V : Space → Space} {x : Space} {Ω : Set Space}


variable {β γ a b : ℝ} {B : Space} {A : Matrix}

theorem Two.reciprocal {f : ℝ → ℝ} (h : Two f 1 a (a^2-b)) :
    Two (fun t => (f t)⁻¹) 1 (-a) (a^2+b) := by
  have r := h.rpow (-1)
  simp only [Real.rpow_neg_one] at r
  convert r using 1 <;> ring

def load (R : ℝ → Space ≃ₜ Space) (β γ : ℝ) (B x : Space) (t : ℝ) :=
  Adiabatic.pressure β γ (Material.F R t x B) (Material.J R t x)⁻¹

def linear (β γ : ℝ) (B : Space) (A : Matrix) :=
  ⟪B,A B⟫ - (‖B‖^2+β*γ)*tr A

def curvature (β γ : ℝ) (B : Space) (A : Matrix) :=
  ‖A B‖^2 - 4*tr A*⟪B,A B⟫ + ‖B‖^2*(2*(tr A)^2+squareTrace A)
    + β*γ*(γ*(tr A)^2+squareTrace A)

theorem pressure_jet (c : Regular R) (j : R 0 = Homeomorph.refl _)
    (d : HasDerivAt (fun t => Fdot R t x) 0 0) (β γ : ℝ) (B : Space) :
    Two (load R β γ B x) (‖B‖^2/2+β) (linear β γ B (grad R x))
      (curvature β γ B (grad R x)) := by
  have z := (jacobi c j d).reciprocal
  have m := ((Two.constant (1/2:ℝ)).mul (carried c j d B).sq_norm).mul z.square
  have e := (Two.constant β).mul (z.rpow γ)
  have i := m.add e
  rw [real_inner_comm B (grad R x B)] at i
  unfold load Adiabatic.pressure linear curvature
  convert i using 1
  · ext t
    ring
  all_goals ring

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
