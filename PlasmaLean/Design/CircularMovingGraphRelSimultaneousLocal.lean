/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSimultaneousCollar

/-! # Transporting the launch constraints to a measured realization -/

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


variable {w w' : Total} {u₀ : MaxwellGroup.State}

theorem CollarLaunch.locality (m : CollarLaunch v x y e Λ tol w w')
    (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (same : ∀ n, (r.run n).w = w')
    (trace : Traced r u)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N) (s₀ : Settings s P M P₀ L c) (pair : Column.Shared x y M P₀) :
    Operation.Local u x y (scaledInner v Λ) (scaledOuter v Λ) 13 := by
  apply r.microscopic_local trace wall ch sg pl pm s₀ pair
  · intro n
    rw [same,nominal_base init r]
    exact m.near
  have eq := Every.launch_eq trace
  rw [same] at eq
  filter_upwards [eq,m.moments] with z e h
  rwa [e]

theorem CollarLaunch.metered
    {r : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    (m : CollarLaunch v x y (Spatial.chargeUnit ε) Λ tol w w')
    (init : Initialized v H x y (Spatial.chargeUnit ε) 1 M P₀ R Λ w u₀)
    (same : ∀ n, (r.run n).w = w') (trace : Traced r u) (h : Instrumented r W u σ F)
    (hc : P.c = c) (hq : P.q = 0.01)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N) (s₀ : Settings s P M P₀ L c) (pair : Column.Shared x y M P₀) :
    ∃ z : MeteredRun v H x y ε P P₀ R N Q L s rate W F Λ tol,
      z.run = r ∧ z.cells = u ∧ z.system = σ :=
  h.metered trace hc hq (m.locality init same trace wall ch sg pl pm s₀ pair)

end Stability


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
