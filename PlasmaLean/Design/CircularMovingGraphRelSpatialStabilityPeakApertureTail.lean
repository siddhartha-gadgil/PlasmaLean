/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureSample

/-! # A common physical aperture on an entire extraction tail -/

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
namespace Stability.Peak

variable {F D Λ tol X : ℝ} {d : 0 ≤ P.A+T*N} {hi : Collision.A+7000 ≤ F}
    {hd : Collision.A+7000 ≤ D} {u : ℝ → Space → Cell}
    {r : CompleteRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d F hi) rate Λ tol}

/-- A tail on which every approximant survives to the endpoint and
stays in the physical support ball, with no new limiting process. -/
structure Tail (r : CompleteRun v H x y e T p P P₀ R N Q L
    (Sensors.radial _ d F hi) rate Λ tol) (X : ℝ) (J : ℕ) : Prop where
  full : ∀ n, (r.run (r.z (n+J))).time = T
  bound : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, physical e P₀ Q X < ‖z.2.2‖ →
    (r.run (r.z (n+J))).f t z = 0

theorem Works.tail (h : Works r X) : ∃ J, Tail r X J := by
  obtain ⟨J,good⟩ := eventually_atTop.1
    ((r.sample.mono.tendsto_atTop.eventually r.full).and h.late)
  exact ⟨J,fun n => (good (n+J) (Nat.le_add_left J n)).1,
    fun n => (good (n+J) (Nat.le_add_left J n)).2⟩

namespace Tail

variable {J : ℕ} (q : Tail r X J)
    (s : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial _ d D hd).theta a.p) ((Sensors.radial _ d D hd).gain a.p P)))
    (fl : L ≤ F) (wide : physical e P₀ Q X ≤ D)

def run (n : ℕ) :
    StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d D hd) Λ
      (r.k (r.z (n+J))) r.meas (r.ε (r.z (n+J))) tol :=
  (r.run (r.z (n+J))).withAperture s fl le_rfl (q.full n) wide (q.bound n)

theorem sample :
    Sample (fun n => (q.run s fl wide n).time) (fun n => (q.run s fl wide n).f)
      T L (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d D hd) P
      (fun i n => r.Y i (r.z (n+J))) id r.g :=
  r.sample.resample (s' := Sensors.radial _ d D hd) rfl
    (Rel.Transfer.Window.fast_smooth _ d).continuous
    (Rel.Transfer.Window.outer_smooth _ d D).continuous
    (φ:=fun n => n+J) (fun _ _ h => Nat.add_lt_add_right h J)

theorem initial (hw : ∀ n, (r.run n).w = (r.run 0).w) :
    (q.run s fl wide 0).w = (r.run 0).w ∧ (q.run s fl wide 0).u₀ = (r.run 0).u₀ :=
  ⟨hw _,(common_data (q.run s fl wide 0).nominal (r.run 0).nominal).2⟩

end Tail

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
