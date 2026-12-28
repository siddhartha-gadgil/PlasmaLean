/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationMicroscopic
public import PlasmaLean.Design.CircularMovingGraphRelPerturbBurn

/-! # The pressure collar protects the operating measurements -/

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


variable {tol : ℝ}

namespace CompleteRun

variable {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)

/-- The same angular redistribution is used for every approximation in
the sequence. In particular it also specifies the initial weak trace. -/
def Modulated (a : Perturb.Profile (Perturb.collar v Λ) tol) (ha : tol ≤ 1) : Prop :=
  ∀ n, (r.run n).w = a.modulate ha (r.run n).base

theorem modulated_local {b : Perturb.Profile (Perturb.collar v Λ) tol} {db : tol ≤ 1}
    (prof : r.Modulated b db)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N) (s₀ : Settings s P M P' L c) (pair : Column.Shared x y M P')
    (trace : Every.Traces a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N)
      r.g (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u) :
    Operation.Local u x y (scaledInner v Λ) (scaledOuter v Λ) 13 := by
  apply r.microscopic_local trace wall ch sg pl pm s₀ pair
  · intro n
    rw [prof n]
    exact b.near db _
  have eq := Every.launch_eq trace
  rw [prof 0] at eq
  exact b.initial_piece db (r.run 0).nominal.2.1 eq

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
