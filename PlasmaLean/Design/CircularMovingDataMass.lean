/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealCoercivity
public import PlasmaLean.Design.CircularMovingRealLoad

/-! # Two-face Fourier load identities -/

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


namespace Frequency



def data (S : Finset FaceMode) (y : Bool → Label) (j : TwoFaces S) :=
  realLoad (y j.1) j.2.val

theorem data_pair {S : Finset FaceMode} (sym : ∀ k ∈ S, -k ∈ S)
    (y : Bool → Label) (cy : ∀ b, Continuous (y b)) (z : TwoFaces S → ℝ) :
    CoilControl.SmoothBoundary.cell (fun q => realPoly S (onFace z false) q * y false q) +
    CoilControl.SmoothBoundary.cell (fun q => realPoly S (onFace z true) q * y true q) =
      ∑ j, z j * data S y j := by
  rw [realLoad_cell sym _ (cy false),realLoad_cell sym _ (cy true),Fintype.sum_prod_type,
    Fintype.sum_bool,add_comm,← Finset.sum_attach S,← Finset.sum_attach S]
  simp [onFace,data,add_comm]

def loadMass (S : Finset FaceMode) (s : ℕ) (y : Label) :=
  ∑ k ∈ S, Frequency.weight s k ^ 2 * ‖loadCoeff y k‖^2

theorem data_mass {S : Finset FaceMode} (sym : ∀ k ∈ S, -k ∈ S)
    (y : Bool → Label) (s : ℕ) :
    (∑ j, (Frequency.weight s (tag S j) * data S y j)^2) =
      (2*π)^4 * (loadMass S s (y false) + loadMass S s (y true)) := by
  have e (b) : (∑ j : ↥S, (Frequency.weight s (tag S (b,j)) * data S y (b,j))^2) =
      (2*π)^4 * loadMass S s (y b) := by
    have h := realLoad_mass sym (y b) (fun k => Frequency.weight s k ^ 2)
      (by simp [Frequency.weight,R])
    rw [← Finset.sum_attach S] at h
    simpa only [Finset.attach_eq_univ,tag,data,Frequency.weight,fold_zero,mul_pow,loadMass] using h
  rw [Fintype.sum_prod_type,Fintype.sum_bool,e,e,add_comm,mul_add]

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
