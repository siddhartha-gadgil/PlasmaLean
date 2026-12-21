/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireSmooth
public import PlasmaLean.Design.CircularWireMaxwell
public import PlasmaLean.Theory.Kinetic.GuidingCentreLittlejohn

/-! # Local charge conservation for regularized wires -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Set
open scoped ContDiff

variable {K : Set Space} {γ : ℝ → Space} {f : ℝ → ℝ}

/-- Apply divergence of curl at permeability one to avoid dividing by a parameter. -/
theorem wire_conservation (hf : ContDiff ℝ ∞ f) (ok : LoopOK K γ) (b : ℝ) (x : Space) :
    divergence (fderiv ℝ (wireCurrent f b γ) x) = 0 := by
  have eq : wireCurrent f b γ = fun y => curl (fderiv ℝ (wireField f 1 b γ) y) := by
    funext y
    rw [(wire_maxwell hf ok 1 b y).2, one_smul]
  rw [eq]
  exact Kinetic.GCLittlejohn.divergence_curl
    ((wireField_smooth hf ok 1 b).contDiffAt.of_le (by simp))

end PlasmaLean.Circular.CoilControl
