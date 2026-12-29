/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureTail

/-! # The same weak pulse indexed by a physical aperture -/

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

namespace Tail

variable {J : ℕ} (q : Tail r X J)
    (s : Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P ((Sensors.radial _ d D hd).theta a.p) ((Sensors.radial _ d D hd).gain a.p P)))
    (fl : L ≤ F) (wide : physical e P₀ Q X ≤ D)
    (hw : ∀ n, (r.run n).w = (r.run 0).w)
    (tr : Every.Traces a.p P masses (charges e) rate T L (Λ*R+T) (P.A+T*N) r.g
      (r.run 0).w (r.run 0).u₀ (H ∘ Dilation.back Λ) r.J u)
    (supp : Aperture.Supported T (physical e P₀ Q X) u)

/-- The same weak data, including the given Maxwell current and all the
local field balances, with one full surviving tail of the original sample. -/
def complete : CompleteRun v H x y e T p P P₀ R N Q L (Sensors.radial _ d D hd) rate Λ tol where
  meas := r.meas
  ε n := r.ε (r.z (n+J))
  k n := r.k (r.z (n+J))
  pos n := r.pos _
  le n := r.le _
  thin := r.thin.comp (r.sample.mono.comp
    (show StrictMono (fun n => n+J) from fun _ _ h => Nat.add_lt_add_right h J)).tendsto_atTop
  unit n := r.unit _
  run := q.run s fl wide
  full := Eventually.of_forall q.full
  Y i n := r.Y i (r.z (n+J))
  z := id
  g := r.g
  J := r.J
  sample := q.sample s fl wide
  law := by
    obtain ⟨a,b⟩ := q.initial s fl wide hw
    rw [a,b]
    exact Aperture.dynamics tr supp wide r.law fl
  whole := by
    obtain ⟨a,b⟩ := q.initial s fl wide hw
    rw [a,b]
    exact r.whole
  energy := by
    obtain ⟨a,b⟩ := q.initial s fl wide hw
    rw [a,b]
    exact Aperture.balance tr supp wide r.raw p
  raw := by
    obtain ⟨a,b⟩ := q.initial s fl wide hw
    rw [a,b]
    exact r.raw
  total := by
    obtain ⟨a,b⟩ := q.initial s fl wide hw
    rw [a,b]
    exact r.total

theorem works (h : Works r X) : Works (q.complete s fl wide hw tr supp) X := by
  obtain ⟨α,pα,slow,b⟩ := h
  have l : StrictMono (fun n => n+J) := fun _ _ lt => Nat.add_lt_add_right lt J
  exact ⟨α,pα,slow,l.tendsto_atTop.eventually b⟩

end Tail

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
