/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Stopping smoothed pulses on a common field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}

variable {d : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {S C₀ : ℝ}

/-- One cap covers the density and the signed gain bound for every prefix. -/
def stopBudget (P : Parameters) (T N : ℝ) :=
  max (P.A+T*N) ((P.loss+shift P)*(P.A+T*N)+N)

theorem StoppedRun.sample (b : LaunchCap.Bounds v H C₀)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (Λ n) (k n) h (δ n) (amp n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (center : ℕ → Space) :
    ∃ U z g, Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget P T N) center (Sensors.radial _ d F hi) P U z g := by
  have bd (n) : P.A+(r n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _
  have ca (n) : (P.loss+shift P)*(P.A+(r n).time*N)+N ≤ stopBudget P T N :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (bd n) (r n).source.safe.loss) _).trans
      (le_max_right _ _)
  exact Pulse.winding_sample (d:=fun _ => 1) (P₀:=fun _ => P₀) (R₀:=fun _ => R)
    (Λ:=Λ) (T:=fun n => (r n).time) (src:=fun n => (r n).source.prefix (r n).le)
    (ρ:=fun _ => P.loss+shift P) (M:=fun _ => P.A) (N:=fun _ => N) (P:=fun _ => Q)
    (R:=fun n => Λ n*R) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D)
    (x₀:=fun n => (r n).w) (u₀:=fun n => (r n).u₀)
    (u:=fun n => prefixHistory (r n).le (r n).u) (f:=fun n => (r n).f)
    b (fun n => (r n).nominal) unit ph (fun n => (r n).background) (fun n => (r n).pulse)
    ct pr pd (fun n => (bd n).trans (le_max_left _ _)) ca pl (fun n => (r n).support)
    (fun n => (r n).le) ps reach bd (fun _ => le_rfl)
    Rel.Transfer.Window.alphaGate_smooth.continuous (Rel.Transfer.Window.outerGate_smooth F).continuous center

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
