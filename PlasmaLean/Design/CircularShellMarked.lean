/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellAction
public import PlasmaLean.Design.CircularShellClock
public import PlasmaLean.Design.CircularShellPotential

/-! # The straight magnetic potential on the swept torus -/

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

open Stress PhaseData

theorem SweptTorus.marked {V : Set Space} {B : Space → Space} {Z : ℝ → Plane} {ω b L : ℝ} {k : ℤ}
    (sw : SweptTorus V B Z ω k) (vac : VacuumField V B)
    (tr : ∀ t, Travels V B (2*π) (Z t)) (pl : 0 < L)
    (mer : meridional (sweptMap B Z ω k) (L • B) 0 = L*(2*π*b)) :
    let K := sweptMap B Z ω k
    Nonempty (MarkedSeed K (B ∘ K) (k-ω/(2*π)) b) := by
  let R := sweepR B Z ω k
  let z := sweepZ B Z ω k
  have emb : EmbeddedTorus R z := sw.2.2.2.2.1
  have ak : AnalyticOnNhd ℝ (torusMap R z) univ := sw.2.2.2.2.2.1
  have per : meridional (torusMap R z) B 0 = 2*π*b := by
    change meridional (torusMap R z) (L • B) 0 = _ at mer
    rw [scale_meridian] at mer
    exact mul_left_cancel₀ pl.ne' mer
  obtain ⟨F,c,af,fx,fu,pot⟩ := shell_potential emb ak sw.2.2.2.2.2.2 vac per
  have tp := (sw.2.1 1 one_pos).periodicTorus
  refine ⟨⟨ak,emb.immersion,?_,?_,F,c,af,fx,fu,sw.clock vac tr,pot⟩⟩
  · intro x t
    simpa only [sweptMap,Prod.mk_add_mk,add_zero] using tp.torusMap_add_θ (x,t)
  · intro x t
    simpa only [sweptMap,Prod.mk_add_mk,add_zero] using tp.torusMap_add_φ (x,t)

end Persist

end PlasmaLean.Circular.Construction.Flow
