/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFloors

/-! # Control-volume estimates with the local integral of the discrepancy -/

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

variable {z α β' C : ℝ} {f : Space → ℝ}

theorem Floor.cut (h : Floor q x y u t C α β' f)
    (j : IntegrableOn (gap v Λ x y u t) q.E) (hz : z ∈ Ioc (0:ℝ) 1) :
    q.tested.cuts.geometry.core z*α + q.tested.cuts.geometry.shell z*β' -
      C*(∫ w in q.Z z, gap v Λ x y u t w) ≤ ∫ w in q.Z z, f w := by
  have m := Ioc_subset_Icc_self hz
  have sub := q.tested.cuts.sub_E m
  have a := nominal_int (α:=α) (β:=β') q.tested.cuts.reg_A.op.measurableSet
    (q.tested.cuts.reg _ m).bd.measure_lt_top.ne
  rw [← q.tested.cuts.nominal_integral m,← integral_const_mul,
    ← integral_sub a ((j.mono_set sub).const_mul C)]
  exact integral_mono_ae (a.sub ((j.mono_set sub).const_mul C)) (h.int.mono_set sub)
    (h.lower.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))

theorem Observed.thermal_integral (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (hz : z ∈ Ioc (0:ℝ) 1) (ht : t ∈ Retain.I) :
    (l'.volume z).energy t = ∫ w in q.Z z, energyDensity σ (Operation.powers a.p P u) q.k t w := by
  have m₀ := Ioc_subset_Icc_self hz
  have sub := (q.tested.cuts.sub_E m₀).trans (subset_closure.trans q.tested.wall)
  have m := q.tested.cuts.reg _ m₀
  obtain ⟨M,k⟩ := σ.total q.meas
  have e := k.density _ ht
  have v := correction (s:=σ) (Operation.powers a.p P u) q.grid q.meas
  have i : IntegrableOn (σ.lab t) (q.Z z) := IntegrableOn.of_bound m.bd.measure_lt_top
    e.1.aestronglyMeasurable M (e.2.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
  rw [h.recorded.heat z hz t ht]
  exact (v.thermal_integral m sub ht i).symm

/-- Deficit estimates at every radius and every time before imposing
a threshold. The same function controls all measured inventories. -/
theorem Small.all_cuts (k : Small q x y u δ) (h : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (th : Spatial.Thermal σ a.p P u) (ha : a.Sharp)
    (hz : z ∈ Ioc (0:ℝ) 1) (ht : t ∈ Retain.I) :
    let err := ∫ w in q.Z z, gap v Λ x y u t w
    Retain.Reference.heat q.tested.cuts.geometry (x.reference ha) (y.reference ha) z t -
        heatCost*err ≤ (l'.volume z).energy t ∧
    ∀ i, Retain.Reference.particles q.tested.cuts.geometry (x.reference ha) (y.reference ha)
        z i t - 10^20*err ≤ ((l'.volume z).species i).inventory t := by
  have i := (k t ht).1
  constructor
  · rw [h.thermal_integral hz ht]
    have e := (heat_floor (x:=x) (y:=y) th ht q (Operation.powers a.p P u)).cut i hz
    simp only [Retain.Reference.heat,Rel.Kernel.Zone.reference]
    linarith only [e]
  intro j
  rw [h.recorded.particles z hz t ht]
  exact (number_floor (x:=x) (y:=y) th ht q j).cut i hz

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
