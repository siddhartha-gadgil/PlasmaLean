/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSeparate
public import PlasmaLean.Design.CircularMovingSpectralLoads

/-! # Derivative estimates for the separate surface spaces -/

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
theorem DerivativeBounds.of_surface_pair
    {A B : SurfacePair →ₗ[ℝ] SurfacePair →ₗ[ℝ] ℝ}
    {s : ℕ} (hs : 2 ≤ s)
    (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2))
    {l : ℝ} (pl : 0 < l)
    (form : ∀ x v, A x v = l * totalEnergy (shape x) (shape v))
    (sy : ∀ x v, A x v = A v x)
    {C : ℝ} (pc : 0 ≤ C)
    (decay : ∀ n i j, |trialMatrix A (pairBuild s n) i j| *
      R (tag (square n) i) (tag (square n) j) ^ (s+4) ≤
      C * min (R (tag (square n) i) 0) (R (tag (square n) j) 0))
    (load : ∀ y, ∃ (f : Bool → Label) (L : ℝ), 0 ≤ L ∧ (∀ b, Continuous (f b)) ∧
      (∀ x, B x y = CoilControl.SmoothBoundary.cell (fun q => synthesis s x.1 q * f false q) +
        CoilControl.SmoothBoundary.cell (fun q => synthesis s x.2 q * f true q)) ∧
      ∀ n, loadMass (square n) s (f false) + loadMass (square n) s (f true) ≤ L) :
    DerivativeBounds A B ((loseOne id).prodMap (loseOne id)) (pairTrials s) := by
  refine DerivativeBounds.of_real_fourier hs square square_symm (pairBuild s)
    (fun n x => readModes s (square n) (separate.symm x)) (fun _ z => ⟨z,rfl⟩) ?_ ?_
    i o oi oo axis ci co nest (fun x => synthesis s x.1) (fun x => synthesis s x.2)
    (fun n z => ⟨height_build s (square_symm n) z false,height_build s (square_symm n) z true⟩)
    shape pl form sy pc (a := 1) (b := 2) (c := 2) zero_le_one (by norm_num) (by norm_num)
    decay ?_ ?_ ?_ load
  · rintro n _ ⟨z,rfl⟩
    change pairBuild s n (readModes s _ (separate.symm (separate (build s (square n) z)))) = _
    rw [separate.symm_apply_apply,read_build]
  · intro n z
    change readModes s _ (separate.symm (separate (build s (square n) z))) = _
    rw [separate.symm_apply_apply,read_build]
  · intro n z
    rw [one_mul,← build_norm]
    exact separate_upper _
  · intro n z
    rw [← build_norm]
    exact separate_lower _
  · intro n z
    rw [← inclusion_build_norm s _ _ hs]
    exact separate_lower (inclusion (build s (square n) z))

end Persist
end PlasmaLean.Circular.Construction.Flow
