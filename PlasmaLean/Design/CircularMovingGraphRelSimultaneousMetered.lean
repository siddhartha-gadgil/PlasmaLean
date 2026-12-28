/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolutionsDevice

/-! # Operating data on the neutral trace with prescribed bulk values -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- The same recorded system is a measured run whenever this trace is
locally unaltered outside the two layers and has the required launch
moments. This does not change the field representative. -/
theorem Instrumented.metered
    {r : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    (h : Instrumented r W u σ F) (trace : Traced r u)
    (hc : P.c = c) (hq : P.q = 0.01)
    (hl : Operation.Local u x y (Dilation.back Λ ⁻¹' core v.R v.z)
      (Dilation.back Λ ⁻¹' core v.S v.w) 13) :
    ∃ z : MeteredRun v H x y ε P P₀ R N Q L s rate W F Λ tol,
      z.run = r ∧ z.cells = u ∧ z.system = σ := by
  have j := Operation.physical_locality h.thermal hc hq hl
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at j
  exact ⟨⟨r,u,trace,hl,σ,h.toCertified,h.gauss,h.sources,h.uniform,j⟩,rfl,rfl,rfl⟩

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
