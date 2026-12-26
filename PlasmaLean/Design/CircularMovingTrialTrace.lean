/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSynthesisSmooth
public import PlasmaLean.Design.CircularMovingSpectralSpace

/-! # Fourier traces and the finite trial maps -/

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




/-- Extract one of the two normalized real sequences. -/
def component (b : Bool) (x : Spectral) : ScalarModes :=
  ⟨fun k => x (b,k),by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have hx := (memℓp_gen_iff hp).mp (lp.memℓp x)
    exact (memℓp_gen_iff hp).mpr
      (hx.comp_injective (show Function.Injective (fun k : FaceMode => (b,k)) from
        fun _ _ e => (Prod.mk.inj e).2))⟩

/-- Heights in the physical angular chart. -/
def height (s : ℕ) (b : Bool) (x : Spectral) : Label := synthesis s (component b x)

/-- Restriction of the full series to a symmetric trial subspace. -/
theorem height_build (s : ℕ) {S : Finset FaceMode} (sym : ∀ k ∈ S, -k ∈ S)
    (z : TwoFaces S → ℝ) (b : Bool) :
    height s b (build s S z) = realPoly S (onFace z b) := by
  have e : amplitude s (component b (build s S z)) = onFace z b :=
    funext (physical_build s S z b)
  funext q
  unfold height synthesis harmonicTerm
  rw [e,realPoly_apply,facePoly,tsum_eq_sum (s := S)]
  intro k hk
  have hn : -k ∉ S := fun m => hk (by simpa using sym _ m)
  simp [realCoeff_apply,onFace,hk,hn]
  exact Or.inl rfl

/-- Lowering the normalization by one derivative preserves every trace. -/
theorem height_inclusion (s : ℕ) (x : Spectral) (b : Bool) :
    height s b (inclusion x) = height (s+1) b x := by
  have e : amplitude s (component b (inclusion x)) = amplitude (s+1) (component b x) :=
    funext (inclusion_physical s x b)
  funext q
  simp only [height,synthesis,harmonicTerm,e]

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
