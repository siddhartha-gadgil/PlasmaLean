/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellLift
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellMoments
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells

/-! # Charge and momentum of the planar phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {T e M P D Z L t : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem sum_charge (z : ℝ × ℝ) :
    lineCharge r z = ∑ i, ∫ p in closedBall (0:Space) L,
      linePhase r.b r.g i z p * charges e i := by
  let u := cellsOf L (linePhase r.b r.g) z
  unfold lineCharge Kinetic.charge
  rw [integral_prod _ (fiber_charge _ u),integral_count]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [species_ae (r.solution.bounds.phase.data z L) i] with p hp
  rw [hp,crop]
  by_cases k : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,k⟩),indicator_of_mem k]
  · rw [indicator_of_notMem (show (i,p) ∉ allSlots L from fun m => k m.2),
      indicator_of_notMem k,zero_mul]

theorem regular_charge (t : ℝ) : Regular t (lineCharge r) := by
  have b := r.solution.bounds.phase
  let V := closedBall (0:Space) L
  let f := fun i (z : ℝ × ℝ) p => linePhase r.b r.g i z p * charges e i
  have m (i) : Measurable (fun z => ∫ y in V, f i z y) :=
    ((b i).1.mul measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  rw [funext (sum_charge r)]
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => m i),
    ∑ i, (r.C * ‖charges e i‖) * volume.real V,fun s _ z => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall (0:Space) L).measure_lt_top ?_
  intro y _
  rw [norm_mul,Real.norm_of_nonneg (b.pos _ _ _)]
  exact mul_le_mul_of_nonneg_right ((b _).2 _ _).2 (norm_nonneg _)

theorem regular_current (t : ℝ) : Regular t (normalCurrent r) :=
  Regular.current (r.solution.bounds.phase.bounded e L) t

variable (c : Coordinates)

theorem map_ball (L : ℝ) :
    MeasurePreserving c.O (volume.restrict (closedBall (0:Space) L))
      (volume.restrict (closedBall (0:Space) L)) := by
  have h := c.O.measurePreserving.restrict_preimage
    (measurableSet_closedBall (x := (0:Space)) (ε := L))
  have e : c.O ⁻¹' closedBall (0:Space) L = closedBall 0 L := by ext x; simp
  rwa [e] at h

def phases (i : Fin 6) (y : XP) := c.phase r i y.1 y.2

theorem on_ball (i : Fin 6) (x : Spacetime) {p : Space} (h : p ∈ closedBall (0:Space) L) :
    c.phase r i x p = linePhase r.b r.g i (c.normalPoint x) (c.O p) := by
  have m : c.O p ∈ closedBall (0:Space) L := by simpa using h
  exact indicator_of_mem m _

theorem density_eq :
    densityOf (charges e) L (phases r c) = scalar c (lineCharge r) := by
  funext x
  rw [scalar,sum_charge,densityOf]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (map_ball c L).integral_comp c.O.toMeasurableEquiv.measurableEmbedding
    (fun p => linePhase r.b r.g i (x.fst,c.axial x.snd) p * charges e i)]
  refine setIntegral_congr_fun measurableSet_closedBall (fun p hp => ?_)
  exact congrArg (· * charges e i) (on_ball r c i x hp)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
