/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPartition

/-! # Simultaneous splitting for physical thermal and inventory signals -/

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

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {W E : Set Space} {V : ℝ} {c : Cube.Cell} {k : Finset Index}

theorem drift (h : c.Valid W V) (pv : 0 ≤ V) : Blended W c.density := by
  have a (t) (ht : t ∈ Retain.I) := h.center pv ht
  have i : Blended W (fun t x => ⟪c.mean t,c.J t x⟫) := by
    have e : (fun t x => ⟪c.mean t,c.J t x⟫) =
        (fun t x => ∑ j : Fin 3, c.mean t j * c.J t x j) := by
      funext t x
      simp only [PiLp.inner_apply,Real.inner_apply]
    rw [e]
    refine Blended.sum (g:=fun j t x => c.mean t j * c.J t x j) (fun j _ => ?_)
    refine (LinearReading.blended (linear_of_weak (h.moments.first j))).scale (M:=V) ?_
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (a t ht)
  have l := i.scale (b:=fun _ => 2) (M:=2) (by norm_num)
  have d := (LinearReading.blended (linear_of_weak h.moments.count)).scale (b:=fun t => ‖c.mean t‖^2)
    (M:=V^2) (fun t ht => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (a t ht) _)
  have e : (fun t x => ‖c.mean t‖^2 * c.ρ t x) = (fun t x => c.ρ t x * ‖c.mean t‖^2) :=
    funext fun _ => funext fun _ => mul_comm _ _
  rw [e] at d
  exact (l.sub d).mask h.reg

theorem thermal (σ : SI.System W) (p : SI.Powers) (g : Grid E W k)
    (m : MeasurableSet W) :
    Blended W (energyDensity σ p k) := by
  let l := σ.meter.correction (σ.signals p) k
  have b := correction (s:=σ) p g m
  have a : Blended W (fun t z => ∑ i : Fin 4, σ.meter.raw i t z) :=
    Blended.sum (g:=σ.meter.raw) fun i _ =>
      LinearReading.blended (linear_of_weak ((σ.u i).weak ((σ.u i).raw_smooth (SI.mass i))))
  have d : Blended W l.directed :=
    Blended.sum (g:=fun j => (l.c j).density) (K:=l.k) fun i hi =>
      drift (b.cells i hi) SI.System.speed_pos
  have e : energyDensity σ p k = (fun t z => (∑ i, σ.meter.raw i t z) - l.directed t z) := by
    funext t z
    change σ.lab t z - (σ.lab t z - _) - _ = _
    rw [sub_sub_cancel]
  rw [e]
  exact a.sub d

theorem particles (σ : SI.System W) (i : Contract.PulseSpecies) :
    Blended W ((σ.u (position i)).number) :=
  LinearReading.blended (linear_of_weak (σ.measured (position i)).count)

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
