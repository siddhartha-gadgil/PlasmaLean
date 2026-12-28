/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellEvolution

/-! # The signed current of the cropped phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {C L R : ℝ} {g : SpaceSlots} {D : Set Space}

theorem finite_phase (k : IsCompact D) (a : ∀ i, LimitBox C (g i)) (t L R : ℝ) :
    FinitePhase t R D (slots (cropped L g)) := by
  have : IsFiniteMeasure (volume.restrict (sectionSet t D)) :=
    Comparison.section_finite t k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  intro i
  have m : Measurable (slots (cropped L g) i) := (cropped_limit L a i).1
  refine Integrable.of_bound m.aestronglyMeasurable C ?_
  filter_upwards with y
  have u := (cropped_limit L a i).2 y.1 y.2
  change ‖cropped L g i y.1 y.2‖ ≤ C
  rw [Real.norm_of_nonneg u.1]
  exact u.2

private theorem read_weight (e : ℝ) (y : Species.Momentum) :
    readE (Species.weight masses (charges e) y) =
      charges e y.1 • Average.V (masses y.1) y.2 := by
  have h (x : Space) : readE (Species.electric x) = x := by
    ext i
    fin_cases i <;> simp [readE,Species.electric]
  rw [Species.weight,map_smul,h]

theorem source_read (a : ∀ i, LimitBox C (g i)) (h : L ≤ R) (e s : ℝ) (x : Space) :
    readE (sourceMoment masses (charges e) L g s x) =
      currentOf masses (charges e) R (slots (cropped L g)) (WithLp.toLp 2 (s,x)) := by
  let z := WithLp.toLp 2 (s,x)
  let u := cellsOf L g z
  have y := Kinetic.momentum_weight u e
  unfold sourceMoment
  rw [← readE.integral_comp_comm y]
  have b : Integrable (fun y => readE (u y • Species.weight masses (charges e) y))
      Species.μ := readE.integrable_comp y
  rw [integral_prod _ b,integral_count]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [cropped_slot a L z i] with p hp
  change u (i,p) = _ at hp
  rw [hp,map_smul,read_weight]
  by_cases j : p ∈ closedBall (0:Space) R
  · rw [indicator_of_mem j]
    rfl
  have j' : p ∉ closedBall (0:Space) L := fun k => j (closedBall_subset_closedBall h k)
  rw [indicator_of_notMem j,cropped,indicator_of_notMem j',
    zero_smul]

theorem source_pure (g : SpaceSlots) (e L s : ℝ) (x : Space) :
    readB (sourceMoment masses (charges e) L g s x) = 0 := by
  have h (x : Space) : readB (Species.electric x) = 0 := by
    ext i
    fin_cases i <;> simp [readB,Species.electric]
  unfold sourceMoment
  rw [← readB.integral_comp_comm (Kinetic.momentum_weight _ e)]
  simp [Species.weight,h]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
