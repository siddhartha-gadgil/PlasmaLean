/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapGlobalFixed
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyBalance

/-! # One Maxwell field for all tests on a fixed winding -/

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

variable {d : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {S C₀ : ℝ}

open PlanarCap Rel.Mild.Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {Λ₀ amp : ℝ}

/-- Arbitrarily fine regularizations on a single fixed winding yield
a whole-space weak solution through every time strictly below the limiting
stop. The launch data are shared across the sequence. -/
theorem StoppedRun.global_energy_solution
    (m : MemLp (H ∘ Dilation.back Λ₀) 2 volume)
    (cH : Measurable (H ∘ Dilation.back Λ₀))
    (thin : Tendsto ε atTop (𝓝 0))
    (b : LaunchCap.Bounds v H C₀)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) Λ₀ (k n) h (δ n) amp)
    (same : ∀ n, (r n).w = (r 0).w)
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (sing : Sample.Singular L rate) (lim : Tendsto δ atTop (𝓝 0)) :
    ∃ Y z g J, Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
        (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d F hi) P Y z g ∧
      GlobalDynamics (Sensors.radial _ d F hi) a.p P masses (charges e) rate S L (Λ₀*R+S) g
        (r 0).w (r 0).u₀ (H ∘ Dilation.back Λ₀) J ∧
      GlobalEnergy (Sensors.radial _ d F hi) a.p P S L g (r 0).w (r 0).u₀ J := by
  obtain ⟨Y,z,g,J,w,j⟩ := StoppedRun.global_solution m cH thin b r same unit ph ct pr pd pl ps reach sing lim
  refine ⟨Y,z,g,J,w,j,?_⟩
  have bd (n) : P.A+(r n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _
  exact w.global_energy (src := fun n => (r n).source.prefix (r n).le)
    (M := fun _ => P.A) (N := fun _ => N) (Q := fun _ => Q) (R := Λ₀ * R)
    (δ := δ) (p := fun n => (r n).pos.le) (D := fun n => (r n).D)
    (x := fun n => (r n).w) (Y := fun n => (r n).u₀)
    (u := fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) j.timeInt j.current bd unit thin
    (fun n => ⟨same n,(common_launch (P := P) (r n).nominal (r 0).nominal).2⟩)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
