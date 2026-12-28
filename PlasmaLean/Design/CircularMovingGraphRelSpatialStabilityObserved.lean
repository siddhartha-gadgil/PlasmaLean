/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityThreshold
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityOpening

/-! # Measured SI histories with centered energy and profile readouts -/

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

open Pulse SheetRun
namespace Stability

open Contract Cuts Burn.Operating Retain
variable {A O E B W D : Set Space} {U : ℝ → Set Space} {M : ℝ}
  {s : Signals} {v : PulseVolume 10}

variable {K : Set Space} {k : Finset (Fin 3 → ℤ)} {L tol : ℝ}
  {f : Thermal} {h : PulseHistory 10} {electric : ℝ → ℝ → ℝ}
  {n : Nested A O E B U}

/-- All measured clauses of `Cuts.Passed`, replacing the equal split by
bounds on the actual opening of every positive cut. -/
structure Observed (n : Nested A O E B U) (s : Signals) (f : Thermal)
    (k : Finset (Fin 3 → ℤ)) (L tol : ℝ) (electric : ℝ → ℝ → ℝ)
    (h : PulseHistory 10) : Prop where
  recorded : Recorded U s (fun r => (f.correction s k).bulk (U r)) h
  electric_eq : h.radialElectricField = electric
  profile : ProfileReadout h U L f.profile
  ledger : MeasuredLedger h
  energy : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I,
    (h.volume r).energy t = f.centered s k (U r) t
  launch : ∀ r ∈ Ioc (0:ℝ) 1, ∀ i,
    rel tol (launchShare i * n.geometry.count (min r (occupied O E)))
      (((h.volume r).species i).inventory 0)

theorem Observed.performance {x y : Retain.Reference} (b : Observed n s f k L tol electric h)
    (p : tol ≤ 0.021)
    (e : Retain.SpatialErrors n.geometry x y (occupied O E) h) :
    FinitePulsePerformance (Retain.spatialTarget n.geometry) h := by
  apply b.ledger.performance e
  have m := (b.launch 1 Retain.full_cut .electron).2
  rw [min_eq_right n.occupied_cut.2,launchShare,one_mul] at m
  exact m.trans (mul_le_mul_of_nonneg_right (by linarith only [p])
    (design_count_pos _ e.cut).le)

theorem system_data {s : SI.System W} {p : SI.Powers}
    (mw : MeasurableSet W) (fin : volume E ≠ ⊤) (m : s.Sources p) :
    ∃ M, Data E W M (s.signals p) := by
  obtain ⟨M,h,n⟩ := s.balances p mw m.toMoments
  exact ⟨M,h,n,⟨fun _ => m.nuclear.slice fin,fun _ l => ae_of_all _ fun x =>
    (m.positive _ l x).1⟩,⟨fun _ => m.heat.slice fin,fun _ l => ae_of_all _ fun x =>
    (m.positive _ l x).2.1⟩,⟨fun _ => m.lightLoss.slice fin,fun _ l => ae_of_all _ fun x =>
    (m.positive _ l x).2.2⟩,fun _ => m.other.slice fin,fun _ => (s.bounded_work p).slice fin⟩

theorem correction {s : SI.System W} (p : SI.Powers)
    (g : Grid E W k) (mw : MeasurableSet W) :
    (s.meter.correction (s.signals p) k).Valid W SI.System.maxSpeed := by
  refine ⟨SI.System.speed_pos,s.extra_weak p mw,?_⟩
  intro i hi
  have h : i.1 ∈ k := (Finset.mem_product.mp hi).1
  exact ⟨g.regular _ h,g.inside _ h,s.measured _⟩

theorem centered {s : SI.System W} {p : SI.Powers}
    (l : Data E W M (s.signals p)) (n : Nested A O E B U)
    (sub : E ⊆ W) (g : Grid E W k) (mw : MeasurableSet W)
    (d : Recorded U (s.signals p) (fun r =>
      (s.meter.correction (s.signals p) k).bulk (U r)) h)
    {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Retain.I) :
    (h.volume r).energy t = s.meter.centered (s.signals p) k (U r) t := by
  have y := n.reg r (Ioc_subset_Icc_self hr)
  have b := n.sub_E (Ioc_subset_Icc_self hr)
  have a := b.trans sub
  have e := l.heat.density t ht
  have il : IntegrableOn ((s.signals p).lab t) (U r) := IntegrableOn.of_bound y.bd.measure_lt_top
    e.1.aestronglyMeasurable M (e.2.filter_mono (ae_mono (Measure.restrict_mono a le_rfl)))
  rw [d.heat r hr t ht]
  exact g.centered (correction p g mw) y b a ht (raw := s.meter.raw) il
    (fun j => s.raw_int y.bd.measure_lt_top.ne j t) (ae_of_all _ (fun z => by
      simp [Thermal.extra]))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
