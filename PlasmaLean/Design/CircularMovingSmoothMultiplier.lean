/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSurfaceValues
public import PlasmaLean.Design.CircularMovingProductCoeff
public import PlasmaLean.Design.CircularMovingComplexLoads
public import PlasmaLean.Design.CircularMovingSpectralConvolution

/-! # Smooth periodic multipliers on the pressure space -/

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

/-- Smooth periodic weights preserve the spectral order of a pressure row. -/
theorem smooth_multiplier (hs : 4 ≤ s) {g : Label} (c : ContDiff ℝ ∞ g)
    (p : Periodic g) : Preserves s g := by
  have ha := loadCoeff_summable s c p
  obtain ⟨x,rfl⟩ := synthesis_inversion hs c.continuous p (realLoad_summable s c p)
  intro y
  have cy := synthesis_continuous hs y
  have py := synthesis_periodic (s := s) y
  have pp : Periodic (synthesis s x * synthesis s y) := by
    constructor
    · intro a b
      simp only [Pi.mul_apply,p.1,py.1]
    · intro a b
      simp only [Pi.mul_apply,p.2,py.2]
  have m := weighted_convolution ha (loadCoeff_synthesis_summable hs y)
  have h := (synthesis_iff_complex hs (c.continuous.mul cy) pp).mpr
  simp_rw [loadCoeff_product hs x cy py] at h
  obtain ⟨w,e⟩ := h m
  exact ⟨w,fun q => congrFun e q⟩

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
