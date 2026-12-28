/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellLaunch

/-! # The physical Maxwell input for the observed sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.SheetRun
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open Pulse.Discrepancy RelBackground Column Column.Sheet Planar
open Average (Spacetime)
open PlanarCap Rel.Kernel.Local.Reaction Pulse.Discrepancy.Rays
open scoped RealInnerProductSpace ContDiff

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {τ M P' D Z : ℝ} {B : ℝ → Space}
    {l₀ r₀ : Seed (charges e)} {C S : ℝ} {I O : Set Space} {y₀ : Space}
    {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {w : Space} {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {b : ℕ → Space} {z : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots}

/-- Both species launches are neutral on the whole line. The step field is
tangent in the comparison frame, so its distributional divergence vanishes
also on balls that intersect the discontinuity. -/
theorem Ready.equations (ref : Ready r y₀ w I O c₀ u) (fl : L ≤ F) (time : τ < S)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (dyn : Pulse.LocalDynamics (Sensors.radial _ pN F hi) a.p P masses (charges e) rate S L g
      (particles x y 1 I O) (launchProfile v H y₀ I O) (fun _ => H y₀)) :
    Common.Equations τ L e g (launchProfile v H y₀ I O) (fun _ => H y₀) := by
  obtain ⟨init,K,eq,n,cap⟩ := Maxwell.Actual.finite_launch x y e I O
  have m : Maxwell.Actual.firstB (launchProfile v H y₀ I O) (H y₀) =
      Maxwell.Plane.trace c₀ B := by
    funext z
    rw [Maxwell.Plane.trace,ref.magnetic,c₀.O.symm_apply_apply]
    exact congrArg (· + H y₀) (read_magnetic _)
  intro b' r' U J R' kJ sub en meas i o
  refine Maxwell.Actual.equations time sample rfl (fun p hp =>
      Transfer.Window.outer_plateau _ pN F p ((mem_closedBall_zero_iff.mp hp).trans fl))
    u.sing h dyn ref.particles_local eq n cap (ae_of_all _ fun _ => read_electric _) ?_
    kJ sub en meas i o
  intro A kA
  rw [m]
  exact Maxwell.Actual.incident_solenoidal c₀ kA u.incident u.tangent

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.SheetRun
