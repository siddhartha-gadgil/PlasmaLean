/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarVector
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellTransfer
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSolution

/-! # A current observable independent of spacetime representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet Pulse.Discrepancy.Comparison
variable {J : Set Space} {F G : Fin 6 → XP → ℝ} {A : ℕ → Fin 6 → XP → ℝ}

variable {G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {T₀ : ℕ → ℝ} {b : ℕ → Space} {η : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {S : ℝ}
    {s : Rel.Transfer.Sensors}

/-- The six-species vector current of the time-slice distribution in the
kinetic normalization. The ball is the velocity support cap of the run. -/
def kineticCurrent (e L : ℝ) (f : Total) (x : Space) :=
  ∑ i, ∫ p in closedBall (0:Space) L,
    f (x,i,p) • (charges e i • V (masses i) p)

def centeredPhase (T₀ : ℕ → ℝ) (G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (b : ℕ → Space) (η : ℕ → ℕ) (n : ℕ) (i : Fin 6) (x : XP) :=
  aligned T₀ G₀ b η i n x.1 x.2

theorem current_represents (sample : Pulse.Sample T₀ f S L C b s par G₀ η g)
    {n : ℕ} (ht : T < T₀ (η n)) (e : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      vectorCurrent e L (centeredPhase T₀ G₀ b η n) (WithLp.toLp 2 (t,x)) =
        kineticCurrent e L (f (η n) t) (x + b (η n)) := by
  have rep (i : Fin 6) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ p : Space,
      G₀ i (η n) (WithLp.toLp 2 (t,x)) p = f (η n) t (x,i,p) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.le) le_rfl)
      (sample.represents i (η n))
  filter_upwards [ae_all_iff.mpr rep,ae_restrict_mem measurableSet_Ioc] with t r h
  have hs (i) : ∀ᵐ x : Space, ∀ᵐ p : Space,
      G₀ i (η n) (WithLp.toLp 2 (t,x+b (η n))) p = f (η n) t (x+b (η n),i,p) :=
    (measurePreserving_add_right volume (b (η n))).quasiMeasurePreserving.ae (r i)
  filter_upwards [ae_all_iff.mpr hs] with x hx
  unfold vectorCurrent currentOf kineticCurrent
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hx i)] with p hp
  have time : WithLp.fst (WithLp.toLp 2 (t,x)) ∈ Ioo 0 (T₀ (η n)) :=
    ⟨h.1,h.2.trans_lt ht⟩
  have mv : Pulse.move (b (η n)) (WithLp.toLp 2 (t,x)) =
      WithLp.toLp 2 (t,x+b (η n)) := by
    simp [Pulse.move,Pulse.offset,← WithLp.toLp_add]
  simp only [centeredPhase,aligned_eq time,centered,mv,hp]

/-- Local space-time L¹ error for a longitudinal component in physical
coordinates. Both the translation and the projection are prescribed. -/
def projectedGap (e L T : ℝ) (J : Set Space) (b v n : Space) (f : ℝ → Total)
    (H : ℝ × ℝ → Space) :=
  ∫ t in Ioc 0 T, ∫ x in J, |⟪kineticCurrent e L (f t) (x+b),v⟫ - H (t,⟪x,n⟫) 1|

theorem gap_le (sample : Pulse.Sample T₀ f S L C b s par G₀ η g)
    {k : ℕ} (ht : T < T₀ (η k)) (compact : IsCompact J)
    (a : Coordinates) {v n : Space}
    (row : ∀ y, a.O y 1 = ⟪y,v⟫) (axis : ∀ y, a.axial y = ⟪y,n⟫)
    (u : Realization T e M P D Z L d par angle H l r₀)
    (fin : FinitePhase T L J (centeredPhase T₀ G₀ b η k)) :
    projectedGap e L T J (b (η k)) v n (f (η k)) (normalCurrent u) ≤
      ∫ x, ‖vectorCurrent e L (centeredPhase T₀ G₀ b η k) x -
        vectorCurrent e L (Plane.phases u a) x‖ ∂Maxwell.tube T J := by
  let C₁ := vectorCurrent e L (centeredPhase T₀ G₀ b η k)
  let C₂ := vectorCurrent e L (Plane.phases u a)
  let j : Space →L[ℝ] ℝ := (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).comp
    a.O.toContinuousLinearEquiv.toContinuousLinearMap
  have diff : Integrable (fun x => C₁ x - C₂ x) (Maxwell.tube T J) :=
    (current_int fin masses_pos (charges e)).sub
      (current_int (Plane.finite_phase u a compact T L) masses_pos (charges e))
  have proj := (j.integrable_comp diff).norm
  refine le_trans ?_ (integral_mono proj diff.norm fun x => ?_)
  · rw [Actual.cylinder_eq compact proj]
    apply le_of_eq
    refine integral_congr_ae ?_
    filter_upwards [current_represents sample ht e] with t r
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae r] with x hx
    change |⟪_,_⟫ - _| =
      ‖a.O (C₁ (WithLp.toLp 2 (t,x)) - C₂ (WithLp.toLp 2 (t,x))) 1‖
    have c₂ : a.O (C₂ (WithLp.toLp 2 (t,x))) = normalCurrent u (t,⟪x,n⟫) := by
      unfold C₂ vectorCurrent
      rw [Plane.current_eq]
      change a.O (a.O.symm (normalCurrent u (t,a.axial x))) = _
      rw [a.O.apply_symm_apply,axis]
    unfold C₁
    rw [map_sub,PiLp.sub_apply,c₂,hx,row,Real.norm_eq_abs]
  · exact (PiLp.norm_apply_le (a.O (C₁ x - C₂ x)) 1).trans_eq (a.O.norm_map _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
