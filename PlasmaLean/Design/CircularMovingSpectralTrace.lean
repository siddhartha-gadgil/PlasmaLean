/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralAlgebra
public import PlasmaLean.Design.CircularMovingSpectralEquilibrium

/-! # Concrete spectral products of boundary vector fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


open Frequency

namespace Frequency

variable {s : ℕ}

open scoped RealInnerProductSpace

/-- The three Cartesian components of a boundary field. -/
abbrev VectorModes := Fin 3 → ScalarModes

theorem has_one (hs : 4 ≤ s) :
    ∃ x : ScalarModes, synthesis s x = (1 : Label) := by
  have c : ContDiff ℝ ∞ (1 : Label) := contDiff_const
  have p : Periodic (1 : Label) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact synthesis_inversion hs c.continuous p (realLoad_summable s c p)

/-- Cartesian synthesis at an angular point. -/
def vectorEval (hs : 4 ≤ s) (q : AnglePoint) : VectorModes →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => (evaluate hs q).comp (ContinuousLinearMap.proj j)))

/-- Pointwise inner product of vector traces. -/
def vectorDot (hs : 4 ≤ s) :
    VectorModes →L[ℝ] VectorModes →L[ℝ] ScalarModes :=
  ∑ j : Fin 3, (spectral_mul hs).bilinearComp (ContinuousLinearMap.proj j)
    (ContinuousLinearMap.proj j)

theorem vectorDot_apply (hs : 4 ≤ s) (f g : VectorModes) : vectorDot hs f g = ∑ j, spectral_mul hs (f j) (g j) := by
  simp only [vectorDot,sum_apply]
  rfl

/-- Spectral realization of the boundary pressure product. -/
def spectralTrace (hs : 4 ≤ s) : TraceProduct VectorModes ScalarModes where
  field := vectorEval hs
  row := evaluate hs
  faithful := fun y h => values_faithful hs y (funext h)
  dot := vectorDot hs
  dot_eval := by
    intro q f g
    rw [vectorDot_apply,map_sum,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    change evaluate hs q (spectral_mul hs (f j) (g j)) = ⟪evaluate hs q (f j),evaluate hs q (g j)⟫
    rw [spectral_mul_apply,Real.inner_apply,mul_comm]
  one := (has_one hs).choose
  one_eval := fun q => congrFun (has_one hs).choose_spec q

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
