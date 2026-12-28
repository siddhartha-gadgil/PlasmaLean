/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellCharge

/-! # Current of the physical rotated phase -/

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

private theorem read_weight (e : ℝ) (y : Species.Momentum) :
    readE (Species.weight masses (charges e) y) =
      charges e y.1 • Average.V (masses y.1) y.2 := by
  have h (x : Space) : readE (Species.electric x) = x := by
    ext i
    fin_cases i <;> simp [readE,Species.electric]
  rw [Species.weight,map_smul,h]

theorem sum_current (z : ℝ × ℝ) :
    normalCurrent r z = ∑ i, ∫ p in closedBall (0:Space) L,
      linePhase r.b r.g i z p • (charges e i • Average.V (masses i) p) := by
  let u := cellsOf L (linePhase r.b r.g) z
  have y := Kinetic.momentum_weight u e
  unfold normalCurrent Kinetic.current Kinetic.flow
  rw [← readE.integral_comp_comm y]
  have q := readE.integrable_comp y
  have a : Integrable (fun x => readE (u x • Species.weight masses (charges e) x))
      Species.μ := q
  rw [integral_prod _ a,integral_count]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [species_ae (r.solution.bounds.phase.data z L) i] with p hp
  change u (i,p) = _ at hp
  rw [hp,crop,map_smul,read_weight]
  by_cases k : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,k⟩),indicator_of_mem k]
  · rw [indicator_of_notMem (show (i,p) ∉ allSlots L from fun m => k m.2),
      indicator_of_notMem k,zero_smul]

variable (c : Coordinates)

theorem current_eq :
    currentOf masses (charges e) L (phases r c) = lift c (normalCurrent r) := by
  funext x
  apply c.O.injective
  change c.O (∑ i, ∫ p in closedBall (0:Space) L,
    c.phase r i x p • (charges e i • Average.V (masses i) p)) =
      c.O (c.O.symm (normalCurrent r (c.normalPoint x)))
  rw [c.O.apply_symm_apply,sum_current,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have y := (map_ball c L).integral_comp c.O.toMeasurableEquiv.measurableEmbedding
    (fun p => linePhase r.b r.g i (c.normalPoint x) p • (charges e i • Average.V (masses i) p))
  refine Eq.trans ?_ y
  refine (c.O.toContinuousLinearEquiv.integral_comp_comm _).symm.trans ?_
  refine setIntegral_congr_fun measurableSet_closedBall fun p hp => ?_
  change c.O (c.phase r i x p • (charges e i • Average.V (masses i) p)) = _
  rw [on_ball r c i x hp,map_smul,map_smul,c.velocity]

theorem actual {K : Set Space} (ht : t ∈ Icc 0 T) (k : IsCompact K) :
    Laws t K (lift c (Line.electric H (normalCurrent r))) (lift c (Line.magnetic H (normalCurrent r)))
      (currentOf masses (charges e) L (phases r c)) (densityOf (charges e) L (phases r c))
      0 (trace c H)
      (trace c (fun z => Line.electric H (normalCurrent r) (t,z)))
      (trace c (fun z => Line.magnetic H (normalCurrent r) (t,z))) := by
  rw [density_eq,current_eq]
  obtain ⟨u,v⟩ := Regular.fields r.incident (J := normalCurrent r)
    (r.solution.bounds.phase.bounded e L) t
  exact lifted c ht.1 k u v (regular_current r t) (regular_charge r t) r.incident (realized r ht)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
