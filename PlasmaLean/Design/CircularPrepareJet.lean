/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftSelection

/-! # Reading the Newton data from a pair of angular labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Labels
variable (g : Labels)

def jac (z : Angles) := fderiv ℂ g.X z (1,0)
def mom (z : Angles) := fderiv ℂ g.W z (1,0) / g.jac z
def phase (z : Angles) := (g.X z,g.mom z)

def jet (ω : ℝ) (H V : Angles → Angles → ℂ) (z : Angles) : JetData where
  X := g.X z
  Xu := fderiv ℂ g.X z (0,1)
  J := g.jac z
  Ja := fderiv ℂ g.jac z (1,0)
  Ju := fderiv ℂ g.jac z (0,1)
  P := g.mom z
  Pa := fderiv ℂ g.mom z (1,0)
  Pu := fderiv ℂ g.mom z (0,1)
  Wu := fderiv ℂ g.W z (0,1)
  Wua := fderiv ℂ (fun w => fderiv ℂ g.W w (0,1)) z (1,0)
  H := H z (g.phase z)
  Hp := V z (g.phase z)
  Hx := fderiv ℂ (H z) (g.phase z) (1,0)
  Hpx := fderiv ℂ (V z) (g.phase z) (1,0)
  Hpp := fderiv ℂ (V z) (g.phase z) (0,1)
  freq := ω

def sources (ω : ℝ) (H V : Angles → Angles → ℂ) : Sources where
  E := fun z => (g.jet ω H V z).E
  T := fun z => (g.jet ω H V z).R / g.jac z
  Q := fun z => (g.jet ω H V z).Hpp / (g.jac z)^2

theorem base (ω : ℝ) (H V : Angles → Angles → ℂ) {z : Angles} (nz : g.jac z ≠ 0) :
    g.state z = (g.jet ω H V z).base := by
  simp only [state,readState,JetData.base,jet,mom,div_mul_cancel₀ _ nz]
  rfl

end Labels

end PlasmaLean.Circular.CoilControl.Newton
