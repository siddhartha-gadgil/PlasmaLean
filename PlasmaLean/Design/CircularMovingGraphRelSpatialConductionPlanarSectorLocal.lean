/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCost

/-! # Patch convergence for the true normal current component -/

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


/-- Embed the true normal component into the comparison slot of the
scalar patch estimate. No physical coordinate is changed. -/
def normalSlot (u : Realization T e M P D Z L d par angle H l r₀) (z : ℝ × ℝ) : Space :=
  normalCurrent u z 2 • EuclideanSpace.single 1 (1:ℝ)

theorem normalSlot_eq (u : Realization T e M P D Z L d par angle H l r₀) (z : ℝ × ℝ) :
    normalSlot u z 1 = normalCurrent u z 2 := by simp [normalSlot]

theorem normalSlot_regular (u : Realization T e M P D Z L d par angle H l r₀) :
    Measurable (normalSlot u) ∧ (∃ A, ∀ t ∈ Icc 0 T, ∀ z, ‖normalSlot u (t,z)‖ ≤ A) := by
  have reg := Plane.regular_current u T
  obtain ⟨K,b⟩ := reg.bound
  refine ⟨((PiLp.continuous_apply 2 _ 2).measurable.comp reg.meas).smul measurable_const,
    K,fun t ht z => ?_⟩
  rw [normalSlot,norm_smul]
  simpa using ((PiLp.norm_apply_le (normalCurrent u (t,z)) 2).trans (b t ht z))

theorem normal_gap_le (sample : Pulse.Sample T₀ f S L C b s par G₀ η g)
    {k : ℕ} (ht : T < T₀ (η k)) (compact : IsCompact J)
    (a : Coordinates) {n : Space}
    (axis : ∀ y, a.axial y = ⟪y,n⟫)
    (u : Realization T e M P D Z L d par angle H l r₀)
    (fin : FinitePhase T L J (centeredPhase T₀ G₀ b η k)) :
    projectedGap e L T J (b (η k)) n n (f (η k)) (normalSlot u) ≤
      ∫ x, ‖vectorCurrent e L (centeredPhase T₀ G₀ b η k) x -
        vectorCurrent e L (Plane.phases u a) x‖ ∂Maxwell.tube T J := by
  let C₁ := vectorCurrent e L (centeredPhase T₀ G₀ b η k)
  let C₂ := vectorCurrent e L (Plane.phases u a)
  let j : Space →L[ℝ] ℝ := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).comp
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
      ‖a.O (C₁ (WithLp.toLp 2 (t,x)) - C₂ (WithLp.toLp 2 (t,x))) 2‖
    have c₂ : a.O (C₂ (WithLp.toLp 2 (t,x))) = normalCurrent u (t,⟪x,n⟫) := by
      unfold C₂ vectorCurrent
      rw [Plane.current_eq]
      change a.O (a.O.symm (normalCurrent u (t,a.axial x))) = _
      rw [a.O.apply_symm_apply,axis]
    have row (y : Space) : a.O y 2 = ⟪y,n⟫ := by
      have b := axis 0
      simp [Coordinates.axial] at b
      simpa [Coordinates.axial,map_sub,b] using axis y
    unfold C₁
    rw [map_sub,PiLp.sub_apply,c₂,hx,row,Real.norm_eq_abs,normalSlot_eq]
  · exact (PiLp.norm_apply_le (a.O (C₁ x - C₂ x)) 2).trans_eq (a.O.norm_map _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
