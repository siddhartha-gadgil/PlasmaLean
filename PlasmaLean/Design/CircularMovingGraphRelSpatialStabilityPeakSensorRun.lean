/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorGain

/-! # Restoring a large-window regularization at unchanged launch data -/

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

open Pulse.Aperture

namespace StoppedRun

variable {F Λ tol δ : ℝ} {d : 0 ≤ P.A+T*N} {hi : Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {k : MaxwellGroup.Kernel} {s : Sensors}
    (r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ tol)
    (src : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial _ d F hi).theta a.p) ((Sensors.radial _ d F hi).gain a.p P)))
    (fl : L ≤ F)
include fl

include src

/-- The large-window run has the same initial data even on an early
terminated approximation. Whenever the old run lasts until the pulse
endpoint we retain its entire trajectory. -/
theorem recover (pt : 0 < T) (ql : Q < L) (pq : P₀ ≤ Q) (pd : 0 < δ) :
    ∃ z : StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d F hi) Λ k h δ tol,
      z.w = r.w ∧ z.base = r.base ∧ z.u₀ = r.u₀ ∧ z.D = r.D ∧
      (r.time = T → z.time = r.time ∧ z.u = r.u ∧ z.f = r.f) := by
  let s' := Sensors.radial _ d F hi
  have cap (S : ℝ) (le : S ≤ T) (t : ℝ) (ht : t ∈ Icc 0 S) : P.A+t*N ≤ s'.v.M :=
    add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) src.safe.growth) _
  by_cases endTime : r.time = T
  · have full := r.recover_pulse src fl endTime
    have run := full.prefix r.pos.le r.le
    have follows := s'.follows_of_pulse a.p P src.safe.growth
      (add_le_add_right (mul_le_mul_of_nonneg_right r.le src.safe.growth) _) run
    have raw := run.uncut_stop s' a.p P r.stop follows (cap _ r.le) rfl
      (Rel.Transfer.Window.outer_plateau _ d F) fl
    exact ⟨⟨r.w,r.u₀,r.base,r.nominal,r.prepared,r.relative,r.D,r.background,
      src,r.u,r.f,full,r.time,r.pos,r.le,run,r.stop,r.support,follows,raw⟩,
      rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨u,f,full⟩ := src.pulse h masses masses_pos k p r.D pd
    (enlarge_start r.prepared.1 pq) r.prepared.2.1 r.prepared.2.2
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop pt ql
  have follows := s'.follows_of_pulse a.p P src.safe.growth
    (add_le_add_right (mul_le_mul_of_nonneg_right le src.safe.growth) _) run
  have raw := run.uncut_stop s' a.p P stop follows (cap _ le) rfl
    (Rel.Transfer.Window.outer_plateau _ d F) fl
  exact ⟨⟨r.w,r.u₀,r.base,r.nominal,r.prepared,r.relative,r.D,r.background,
    src,u,f,full,S,ps,le,run,stop,support,follows,raw⟩,
    rfl,rfl,rfl,rfl,fun a => (endTime a).elim⟩

end StoppedRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
