/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticShear

/-! # The exact range of two pressure derivatives with a fixed surface velocity -/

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

variable {A E : Matrix} {n B Y Z T : Space} {β γ r s : ℝ}


/-- Failure of the initial velocity gradient to preserve the tangent plane. -/
def Tilts (A : Matrix) (n : Space) :=
  ∃ T, ⟪T,n⟫ = 0 ∧ ⟪A T,n⟫ ≠ 0

def normalColumn (β γ : ℝ) (B : Space) (A : Matrix) (n : Space) (r : ℝ) :=
  ((linear β γ B A - r) / (‖B‖^2 + β*γ)) • n

def baseline (β γ : ℝ) (B : Space) (A : Matrix) (n : Space) (r : ℝ) :=
  adjust A n (normalColumn β γ B A n r)

def column (β γ : ℝ) (B : Space) (A : Matrix) (n T : Space) (r s : ℝ) :=
  normalColumn β γ B A n r +
    ((s - curvature β γ B (baseline β γ B A n r)) /
      (2 * (‖B‖^2 + β*γ) * ⟪A T,n⟫)) • T

variable (a : ‖n‖ = 1) (b : ⟪B,n⟫ = 0) (p : ‖B‖^2+β*γ ≠ 0)

include a b p

theorem baseline_linear (A : Matrix) (r : ℝ) :
    linear β γ B (baseline β γ B A n r) = r := by
  rw [baseline,adjust_linear b,normalColumn,real_inner_smul_left,
    real_inner_self_eq_norm_sq,a]
  field_simp
  ring

theorem column_exact (c : ⟪T,n⟫ = 0) (d : ⟪A T,n⟫ ≠ 0) (r s : ℝ) :
    let E := adjust A n (column β γ B A n T r s)
    Agrees A E n ∧ linear β γ B E = r ∧ curvature β γ B E = s := by
  refine ⟨adjust_agrees _ _ _,?_⟩
  let L := baseline β γ B A n r
  let k := (s - curvature β γ B L) / (2 * (‖B‖^2 + β*γ) * ⟪A T,n⟫)
  have i : ⟪k • T,n⟫ = 0 := by rw [real_inner_smul_left,c,mul_zero]
  have e : L T = A T := adjust_agrees _ _ _ T c
  rw [column,← adjust_twice]
  change linear β γ B (adjust L n (k • T)) = r ∧ curvature β γ B (adjust L n (k • T)) = s
  rw [adjust_linear b,i,mul_zero,sub_zero,shear_curvature b i,map_smul,
    real_inner_smul_left,e]
  refine ⟨baseline_linear a b p _ _,?_⟩
  unfold k
  field_simp
  ring

theorem reachable_iff (A : Matrix) (r s : ℝ) :
    (∃ E, Agrees A E n ∧ linear β γ B E = r ∧ curvature β γ B E = s) ↔
      Tilts A n ∨ curvature β γ B (baseline β γ B A n r) = s := by
  constructor
  · rintro ⟨E,g,j,h⟩
    by_cases w : Tilts A n
    · exact Or.inl w
    right
    let L := baseline β γ B A n r
    have y : Agrees A L n := adjust_agrees _ _ _
    have z : Agrees L E n := fun x i => (g _ i).trans (y _ i).symm
    let Y := E n - L n
    have q : E = adjust L n Y := z.exact a
    have t : ⟪Y,n⟫ = 0 := by
      rw [q,adjust_linear b,show linear β γ B L = r from baseline_linear a b p _ _] at j
      exact (mul_eq_zero.mp (sub_eq_self.mp j)).resolve_left p
    have v : ⟪L Y,n⟫ = 0 := by
      rw [y _ t]
      exact not_not.mp (fun l => w ⟨Y,t,l⟩)
    rw [q,shear_curvature b t,v,mul_zero,add_zero] at h
    exact h
  rintro (⟨T,c,d⟩|h)
  · exact ⟨_,column_exact a b p c d r s⟩
  exact ⟨_,adjust_agrees _ _ _,baseline_linear a b p A r,h⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
