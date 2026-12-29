/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupKinetic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupSharp
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSpatialTotal
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostCells

/-! # Launch readings on the six physical populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost
open Rel.Kernel.Local.Reaction (species_ae)

variable {u : Cell} {f : Densities}

def totalHeat (u : Cell) : ℝ :=
  ∑ i : Fin 6, ∫ p, u (i,p) * shellK (masses i) p

theorem counts (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y) :
    rawCount u 0 = (∫ p, f.D p) ∧
    rawCount u 1 = (∫ p, f.T p) ∧
    rawCount u 2 = ∫ p, f.E p := by
  unfold rawCount
  exact ⟨integral_congr_ae (species_ae e 0),integral_congr_ae (species_ae e 1),
    integral_congr_ae (species_ae e 2)⟩

theorem heats (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y) :
    totalHeat u = cellHeat u ∧ cellHeat u =
      (∫ p, f.D p * shellK (masses 0) p) + (∫ p, f.T p * shellK (masses 1) p) +
      (∫ p, f.E p * shellK (masses 2) p) := by
  have k (i : Fin 6) :
      (∫ p, u (i,p) * shellK (masses i) p) =
        (∫ p, f.val (i,p) * shellK (masses i) p) :=
    integral_congr_ae ((species_ae e i).mono fun p h => congrArg (· * shellK (masses i) p) h)
  simp only [totalHeat,cellHeat,k,Fin.sum_univ_succ]
  simp [Densities.val,add_assoc]

theorem empty (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y)
    (i : Fin 6) (h : 3 ≤ i) : ∀ᵐ p, u (i,p) = 0 := by
  filter_upwards [species_ae e i] with p hp
  rw [hp]
  fin_cases i <;> norm_num [Densities.val] at *

theorem empty_count (e : ∀ᵐ y ∂Flight.Species.μ, u y = f.val y)
    (i : Fin 6) (h : 3 ≤ i) : rawCount u i = 0 :=
  integral_eq_zero_of_ae (empty e i h)

/-- All moments use the same six L¹ populations. -/
structure Reading (u : Cell) : Prop where
  nonneg : 0 ≤ rawCount u 2
  deuterons : rawCount u 0 = rawCount u 2 / 2
  tritons : rawCount u 1 = rawCount u 2 / 2
  absent : ∀ i : Fin 6, 3 ≤ i → rawCount u i = 0
  stocks : totalHeat u = cellHeat u
  budget : cellHeat u ≤ 48.84 * rawCount u 2

theorem Reading.fuel (j : Reading u) : rawCount u 0 + rawCount u 1 = rawCount u 2 := by
  rw [j.deuterons,j.tritons,add_halves]

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
