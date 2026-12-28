/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCenter

/-! # A pointwise comparison for measured grid-centered thermal energy -/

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

open Contract Cuts Rel.Transfer
variable {a : Rel.Kernel.Preparation} {c n t : ℝ} {x : Rel.Kernel.Zone a c n}
    {P : Parameters} {u : ℝ → Space → Cell}
    {W : Set Space} {σ : SI.System W} {z : Space}

open SI.System

variable {E : Set Space} {k : Finset (Fin 3 → ℤ)} {p : SI.Powers}

abbrev energyDensity (σ : SI.System W) (p : SI.Powers) (k : Finset (Fin 3 → ℤ)) :=
  (σ.meter.correction (σ.signals p) k).thermal σ.lab

theorem density_grid (σ : SI.System W) (p : SI.Powers)
    {j : Fin 3 → ℤ} (m : j ∈ k) (l : z ∈ unitCube j) (t : ℝ) :
    energyDensity σ p k t z =
      ∑ i : Fin 4, centeredMoment ((σ.meter.correction (σ.signals p) k).c (j,i))
        (σ.meter.raw i) t z := by
  let q := σ.meter.correction (σ.signals p) k
  have a : σ.lab t z - q.X t z = ∑ i, σ.meter.raw i t z := by
    change σ.lab t z - (σ.lab t z - _) = _
    rw [sub_sub_cancel]
  change σ.lab t z - q.X t z -
    (∑ b ∈ k ×ˢ (Finset.univ : Finset (Fin 4)), (q.c b).density t z) = _
  rw [a,sub_eq_iff_eq_add,Finset.sum_product,Finset.sum_eq_single_of_mem j m]
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = centeredMoment (q.c (j,i)) (σ.meter.raw i) t z + (q.c (j,i)).density t z
    simp only [Cube.Cell.density,show (q.c (j,i)).F = unitCube j from rfl,
      indicator_of_mem l,centeredMoment]
    ring
  intro u _ n
  have o : z ∉ unitCube u := fun h => n ((cube_floor h).symm.trans (cube_floor l))
  exact Finset.sum_eq_zero fun i _ => by
    simp only [Cube.Cell.density,show (q.c (u,i)).F = unitCube u from rfl,indicator_of_notMem o]

theorem density_int (σ : SI.System W) (p : SI.Powers) (g : Grid E W k)
    (mw : MeasurableSet W) (d : Regular E) (ht : t ∈ Retain.I) :
    IntegrableOn (energyDensity σ p k t) E := by
  have a := (correction (s:=σ) p g mw).directed_int d ht
  have b : IntegrableOn (fun z => ∑ i, σ.meter.raw i t z) E :=
    integrable_finsetSum _ fun i _ => σ.raw_int d.bd.measure_lt_top.ne i t
  apply (b.sub a).congr
  exact ae_of_all _ fun z => by
    change _ - _ = σ.lab t z - (σ.lab t z - _) - _
    rw [sub_sub_cancel]

def heatCost := max (10^20:ℝ) (4*(10^20*(2*maxSpeed)^2))

theorem heatCost_pos : 0 < heatCost := lt_max_of_lt_left (by norm_num)

theorem center_sum (th : Spatial.Thermal σ a.p P u) (g : Grid E W k)
    (mw : MeasurableSet W) (ht : t ∈ Retain.I) (x : Rel.Kernel.Zone a c n)
    {j : Fin 3 → ℤ} (m : j ∈ k) (l : z ∈ unitCube j) :
    10^20*n*(Fusion.keV*x.measured t) -
      heatCost*‖Operation.restore u t z - (inventory x).cell t‖ ≤
      energyDensity σ p k t z := by
  let q := σ.meter.correction (σ.signals p) k
  have h (i : Fin 4) := centered_lower th ht x i z ((q.c (j,i)).mean t)
    (((correction (s:=σ) p g mw).cells (j,i)
      (Finset.mem_product.mpr ⟨m,Finset.mem_univ i⟩)).center speed_pos ht)
  rw [density_grid _ _ m l]
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,SI.vel_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ)]
  gcongr
  exact le_max_right ..

theorem center_nonneg (th : Spatial.Thermal σ a.p P u)
    {j : Fin 3 → ℤ} (m : j ∈ k) (l : z ∈ unitCube j) :
    0 ≤ energyDensity σ p k t z := by
  rw [density_grid _ _ m l]
  apply Finset.sum_nonneg
  intro i _
  let q := σ.meter.correction (σ.signals p) k
  rw [show centeredMoment (q.c (j,i)) (σ.meter.raw i) t z = _ from
    centered_value th i ((q.c (j,i)).mean t) t z]
  exact integral_nonneg fun _ => sq_nonneg _

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
