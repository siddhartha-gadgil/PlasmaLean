/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardFlow
public import PlasmaLean.Design.CircularPicardEndpoint

/-! # Analyticity of the full magnetic return on the launch domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem return_analytic {p : Poly} (F : Flow p (2*π)) :
    ∀ z ∈ F.LaunchDomain, AnalyticAt ℝ F.returnMap z := by
  intro z hz
  exact Picard.endpoint (V := speed p) (X := F.u) (a := -(2*π)) (b := 2*π) (z := z)
    ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩ (mem_interior_iff_mem_nhds.mp hz)

end PlasmaLean.Circular.Construction.Flow
