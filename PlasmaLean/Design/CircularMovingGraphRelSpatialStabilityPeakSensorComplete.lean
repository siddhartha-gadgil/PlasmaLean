/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorRestore

/-! # The restored observer preserves the weak solution and work criterion -/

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
namespace CompleteRun

variable {F Λ tol : ℝ} {d : 0 ≤ P.A+T*N} {hi : Collision.A+7000 ≤ F}
    {s : Sensors} {r : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

namespace Restoration

variable {u : ℝ → Space → Cell} (j : Restoration r d hi) (fl : L ≤ F)
    (tr : Every.Traces a.p P masses (charges e) rate T L (Λ*R+T) (P.A+T*N) r.g
      (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u)

def complete : CompleteRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d F hi) rate Λ tol where
  meas := r.meas
  ε := r.ε
  k := r.k
  pos := r.pos
  le := r.le
  thin := r.thin
  unit := r.unit
  run := j.runs
  full := r.full.mono fun n a => (j.retained n a).1.trans a
  Y := j.Y
  z := r.z
  g := r.g
  J := r.J
  sample := j.sample
  law := by
    rw [j.launch,j.field]
    exact Aperture.recover tr r.law r.whole fl
  whole := by
    rw [j.launch,j.field]
    exact r.whole
  energy := by
    rw [j.launch,j.field]
    have supp : Aperture.Supported T L u := fun t _ => ae_of_all _ (tr.support t)
    exact Aperture.balance tr supp fl r.raw p
  raw := by
    rw [j.launch,j.field]
    exact r.raw
  total := by
    rw [j.launch,j.field]
    exact r.total

open Stability.Peak

theorem work {B : ℝ} : Works (j.complete fl tr) B ↔ Works r B := by
  have same : ∀ᶠ n in atTop, (j.runs (r.z n)).u = (r.run (r.z n)).u :=
    r.sample.mono.tendsto_atTop.eventually (r.full.mono fun n h => (j.retained n h).2.1)
  unfold Works
  refine exists_congr fun α => and_congr_right fun _ => and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards [same] with n eq
  change PathCap.Budget α (Species.E (r.k (r.z n)) p (j.runs (r.z n)).u) T B ↔ _
  rw [eq]

end Restoration

end CompleteRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
