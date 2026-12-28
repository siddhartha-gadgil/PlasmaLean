/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailFixed
public import PlasmaLean.Design.CircularMovingGraphRelRetardedShort

/-! # The unsmoothed pulse together with its surviving approximations -/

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


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


/-- The regularizations on a single winding survive for the full prescribed
duration. The same sample defines the weak kinetics, electromagnetic field,
physical source and energy accounting. -/
structure CompleteRun (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (e T : ℝ)
    (p : 0 ≤ T) (P : Parameters) (P₀ R N Q L : ℝ)
    (s : Sensors) (rate : Fin 6 → ℝ → ℝ) (Λ : ℝ) (amp : ℝ := 0) where
  meas : ∀ i, Measurable (rate i)
  ε : ℕ → ℝ
  k : ℕ → MaxwellGroup.Kernel
  pos : ∀ n, 0 < ε n
  le : ∀ n, ε n ≤ 1
  thin : Tendsto ε atTop (𝓝 0)
  unit : ∀ n, (k n).UnitAt (ε n)
  run : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s Λ (k n) meas (ε n) amp
  full : ∀ᶠ n in atTop, (run n).time = T
  Y : Fin 6 → ℕ → Average.Spacetime → Space → ℝ
  z : ℕ → ℕ
  g : Fin 6 → Average.Spacetime → Space → ℝ
  J : ℝ → MaxwellGroup.State
  sample : Pulse.Sample (fun n => (run n).time) (fun n => (run n).f) T L
    (stopBudget P T N) (fun _ => 0) s P Y z g
  law : GlobalDynamics s a.p P masses (charges e) rate T L (Λ*R+T) g (run 0).w (run 0).u₀
    (H ∘ Dilation.back Λ) J
  whole : WholePulse a.p P masses (charges e) rate T L (Λ*R+T) (P.A+T*N) g
    (run 0).w (run 0).u₀ (H ∘ Dilation.back Λ) J
  energy : GlobalEnergy s a.p P T L g (run 0).w (run 0).u₀ J
  raw : RawEnergy a.p P T L g (run 0).w (run 0).u₀ J
  total : CoilEnergy a.p P T L g (run 0).w (run 0).u₀ (H ∘ Dilation.back Λ) J

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
