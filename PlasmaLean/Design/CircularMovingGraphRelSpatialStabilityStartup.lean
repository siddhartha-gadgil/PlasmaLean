/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCosts

/-! # A global comparison of actual launch heat and electrons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Rel.Transfer PhotonCost PhaseData

def referenceHeat (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) :=
  volume.real (core v.R v.z) * x.thermal 0 +
    volume.real (core v.S v.w \ core v.R v.z) * (0.9 * y.thermal 0)

/-- No moment preservation is required, even on the two interfacial
layers. These are global measurements of the actual kinetic launch. -/
theorem startup (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (pl : 0 < Λ) (tr : Traced r u) :
    rel tol (pulseVolume v) (electrons u Λ) ∧
    rel tol (referenceHeat v x y) (heat u Λ) := by
  constructor
  · have a := readings (v:=v) (tol:=tol) (X:=1) (Y:=0.9) pl (electrons_int tr)
    suffices j : ∀ᵐ z,
        (z ∈ scaledInner v Λ → rel tol 1 (rawCount (u 0 z) 2)) ∧
        (z ∉ scaledInner v Λ → z ∈ scaledOuter v Λ →
          rel tol 0.9 (rawCount (u 0 z) 2)) ∧
        (z ∉ scaledOuter v Λ → rawCount (u 0 z) 2 = 0) by
      simpa only [electrons,pulseVolume,mul_one,mul_comm _ (0.9:ℝ)] using a j
    filter_upwards [compared tr] with z e
    refine ⟨fun k => ((e.1 k).costs cfg h.inner (tr.support 0 z)).1,
      fun j k => ((e.2.1 j k).costs cfg h.outer (tr.support 0 z)).1,?_⟩
    intro l
    rw [e.2.2 l,rawCount]
    exact integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) 2)
  apply readings (v:=v) (tol:=tol) (X:=x.thermal 0) (Y:=0.9*y.thermal 0) pl (heat_int tr)
  filter_upwards [compared tr] with z e
  refine ⟨fun k => ?_,fun j k => ((e.2.1 j k).costs cfg h.outer (tr.support 0 z)).2,
    fun l => by rw [e.2.2 l,cellHeat_zero]⟩
  simpa only [one_mul] using ((e.1 k).costs cfg h.inner (tr.support 0 z)).2

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
