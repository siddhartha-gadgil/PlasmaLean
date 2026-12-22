/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSeparate
public import PlasmaLean.Design.CircularWallSurfaceTerm

/-! # Per-sheet surface energy allowance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem surface_allowance (i : ClockFace) {A : Label} (ca : Continuous A)
    (per : ∀ d, (∀ q, i.toTestFace.map (q+d)=i.toTestFace.map q) → ∀ q, A (q+d)=A q) :
    ∃ J : ℝ, 0<J ∧ ∀ ρ, Continuous ρ → -J*i.mass ρ ≤ surfaceTerm A ρ := by
  let b := fun q => A q / (i.speed q)^2
  have ps (q) := pow_pos (i.pos.trans_le (i.le q)) 2
  have cb : Continuous b := ca.div (i.an.continuous.pow 2) (fun q => (ps q).ne')
  have pb (d) (h : ∀ q, i.toTestFace.map (q+d)=i.toTestFace.map q) (q) :
      b (q+d) = b q := by
    unfold b
    rw [per d h,clock_periods i.vel d h]
  obtain ⟨J,pj,bd⟩ := periodic_scalar_bound cb
    (fun x y => by simpa using pb (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y))
    (fun x y => by simpa using pb (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y))
  exact ⟨J,pj,fun ρ cρ => surface_bound i ca cρ fun q =>
    (le_div_iff₀ (ps q)).mp (abs_le.mp (bd q)).1⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
