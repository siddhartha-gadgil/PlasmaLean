/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTrialTrace

/-! # Derivative estimates for the normalized Hilbert spaces -/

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

/-- Use the actual synthesis maps and the compact Hilbert inclusion. -/
theorem DerivativeBounds.of_spectral
    {A B : Spectral →ₗ[ℝ] Spectral →ₗ[ℝ] ℝ}
    {s : ℕ} (hs : 2 ≤ s)
    (S : ℕ → Finset FaceMode) (sym : ∀ n k, k ∈ S n → -k ∈ S n)
    (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (shape : ∀ x, ShapeDerivative i o (height s false x) (height s true x))
    {l : ℝ} (pl : 0 < l)
    (form : ∀ x v, A x v = l * totalEnergy (shape x) (shape v))
    (sy : ∀ x v, A x v = A v x)
    {C : ℝ} (pc : 0 ≤ C)
    (decay : ∀ n i j, |trialMatrix A (build s (S n)) i j| *
      R (tag (S n) i) (tag (S n) j) ^ (s+4) ≤
      C * min (R (tag (S n) i) 0) (R (tag (S n) j) 0))
    (load : ∀ y, ∃ (f : Bool → Label) (L : ℝ), 0 ≤ L ∧ (∀ b, Continuous (f b)) ∧
      (∀ x, B x y = CoilControl.SmoothBoundary.cell (fun q => height s false x q * f false q) +
        CoilControl.SmoothBoundary.cell (fun q => height s true x q * f true q)) ∧
      ∀ n, loadMass (S n) s (f false) + loadMass (S n) s (f true) ≤ L) :
    DerivativeBounds A B inclusion (fun n => LinearMap.range (build s (S n))) := by
  refine DerivativeBounds.of_real_fourier hs S sym (fun n => build s (S n))
    (fun n => readModes s (S n)) (fun _ z => ⟨z,rfl⟩) ?_ (fun n => read_build s (S n))
    i o oi oo axis ci co nest (height s false) (height s true)
    (fun n z => ⟨height_build s (sym n) z false,height_build s (sym n) z true⟩)
    shape pl form sy pc (a := 1) (b := 1) (c := 1) zero_le_one zero_le_one zero_le_one
    decay ?_ ?_ ?_ load
  · rintro n _ ⟨z,rfl⟩
    rw [read_build]
  · intro n z
    rw [one_mul,build_norm]
  · intro n z
    rw [one_mul,build_norm]
  · intro n z
    rw [one_mul,inclusion_build_norm s _ _ hs]

end Persist
end PlasmaLean.Circular.Construction.Flow
