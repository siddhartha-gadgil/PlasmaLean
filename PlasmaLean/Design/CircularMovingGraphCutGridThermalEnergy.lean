/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutGridThermal

/-! # Four thermal species on the unit grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts


open Cuts.Cube Bath.Burn.Retain Metric

variable {E W D A O B bad : Set Space} {k : Finset (Fin 3 → ℤ)}
  {ρ : Fin 4 → ℝ → Space → ℝ} {J : Fin 4 → ℝ → Space → Space} {X : ℝ → Space → ℝ}
  {r R M L N V t : ℝ}

/-- Raw second moment centered using the velocity on the whole grid cell,
including when the observation cut only overlaps part of the cell. -/
def centeredMoment (c : Cube.Cell) (raw : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  raw t x - 2 * ⟪c.mean t,c.J t x⟫ + c.ρ t x * ‖c.mean t‖^2

theorem Grid.centered (g : Grid E W k) (valid : (thermalGrid k ρ J X).Valid W V)
    (d : Regular D) (sub : D ⊆ E) (dw : D ⊆ W) (ht : t ∈ I)
    {raw : Fin 4 → ℝ → Space → ℝ} {lab : ℝ → Space → ℝ}
    (il : IntegrableOn (lab t) D) (ir : ∀ j, IntegrableOn (raw j t) D)
    (eq : ∀ᵐ x ∂volume.restrict D, lab t x - X t x = ∑ j, raw j t x) :
    mass D lab t - (thermalGrid k ρ J X).bulk D t =
    ∑ i ∈ k, ∑ j : Fin 4, ∫ x in D ∩ unitCube i,
      centeredMoment ((thermalGrid k ρ J X).c (i,j)) (raw j) t x := by
  let u := thermalGrid k ρ J X
  let f := fun p : (Fin 3 → ℤ) × Fin 4 =>
    (unitCube p.1).indicator (centeredMoment (u.c p) (raw p.2) t)
  have b : ∀ p ∈ u.k, IntegrableOn (f p) D := by
    intro p hp
    have a := valid.cells p hp
    obtain ⟨a₁,a₂⟩ := a.parts d ht
    exact (integrable_indicator_iff a.reg.op.measurableSet).mpr (by
      unfold IntegrableOn
      rw [Measure.restrict_restrict a.reg.op.measurableSet,inter_comm]
      exact ((ir p.2).mono_set inter_subset_left |>.sub a₁).add a₂)
  rw [← valid.thermal_integral d dw ht il]
  trans ∫ x in D, ∑ p ∈ u.k, f p x
  · apply integral_congr_ae
    filter_upwards [eq,g.cover.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))]
      with x hx ex
    obtain ⟨i,hi,xi⟩ := ex
    change lab t x - X t x - (∑ p ∈ k ×ˢ (Finset.univ : Finset (Fin 4)),
      (u.c p).density t x) = ∑ p ∈ k ×ˢ (Finset.univ : Finset (Fin 4)), f p x
    rw [hx,sub_eq_iff_eq_add,← Finset.sum_add_distrib,Finset.sum_product,
      Finset.sum_eq_single_of_mem i hi]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f,Cube.Cell.density,show (u.c (i,j)).F = unitCube i from rfl,
        indicator_of_mem xi,centeredMoment]
      ring
    intro l _ ne
    have out : x ∉ unitCube l := fun h => ne ((cube_floor h).symm.trans (cube_floor xi))
    exact Finset.sum_eq_zero fun j _ => by
      simp only [f,Cube.Cell.density,show (u.c (l,j)).F = unitCube l from rfl,
        indicator_of_notMem out,add_zero]
  rw [integral_finsetSum u.k b]
  unfold u thermalGrid
  simp only [Finset.sum_product]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
    setIntegral_indicator (g.regular _ hi).op.measurableSet

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
