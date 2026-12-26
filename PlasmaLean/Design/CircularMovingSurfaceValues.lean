/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPairTrials
public import PlasmaLean.Design.CircularMovingDerivativeEquilibrium

/-! # Surface displacements and weighted loads -/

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

/-- Linear synthesis of angular heights. -/
def values (hs : 4 ≤ s) : ScalarModes →ₗ[ℝ] Label where
  toFun := synthesis s
  map_add' x y := funext fun q => map_add (evaluate hs q) x y
  map_smul' c x := funext fun q => map_smul (evaluate hs q) c x

theorem values_faithful (hs : 4 ≤ s) (x : ScalarModes) (e : values hs x = 0) : x = 0 :=
  synthesis_injective hs (e.trans (map_zero (values hs)).symm)

theorem values_regular (hs : 4 ≤ s) (h : 6 ≤ s) (x : ScalarModes) :
    ContDiff ℝ 2 (values hs x) ∧
      (∀ a t, values hs x (a+2*π,t) = values hs x (a,t)) ∧
      ∀ a t, values hs x (a,t+2*π) = values hs x (a,t) :=
  ⟨synthesis_smooth (m := 2) h x,(synthesis_periodic x).1,(synthesis_periodic x).2⟩

/-- Pointwise multiplier property of a scalar weight on the row space. -/
def Preserves (s : ℕ) (g : Label) : Prop :=
  ∀ y : ScalarModes, ∃ w : ScalarModes, ∀ z, synthesis s w z = g z * synthesis s y z

theorem area_load (hs : 4 ≤ s) (i : CurvedFace) (m : Preserves s i.area)
    (l : ℝ) (y : ScalarModes) :
    ∃ w : ScalarModes, ∀ x : ScalarModes,
      l * weightedRow i (synthesis (s+1) x) (synthesis s y) =
        CoilControl.SmoothBoundary.cell (fun q => synthesis (s+1) x q * synthesis s w q) := by
  obtain ⟨w,hw⟩ := m y
  refine ⟨l • w, fun x => ?_⟩
  erw [cell_eq ((synthesis_continuous (s := s+1) (by omega) x).mul
    (synthesis_continuous hs (l • w))),weightedRow,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [Pi.mul_apply,← evaluate_apply hs q (l • w), map_smul, evaluate_apply, hw]
  simp only [smul_eq_mul]
  ring

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
