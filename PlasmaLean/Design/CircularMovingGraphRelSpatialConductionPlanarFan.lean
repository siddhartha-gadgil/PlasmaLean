/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTurn

/-! # Slices of the expanding front -/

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

def front (h : ℝ) := {z : ℝ × ℝ | z.1 ∈ Ioc 0 h ∧ -z.1 < z.2 ∧ z.2 < z.1}

theorem front_meas (h : ℝ) : MeasurableSet (front h) :=
  (measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))

theorem front_in (h : ℝ) : front h ⊆ Icc 0 h ×ˢ Icc (-h) h := by
  rintro z ⟨⟨a,b⟩,l,r⟩
  exact ⟨⟨a.le,b⟩,⟨(neg_le_neg b).trans l.le,r.le.trans b⟩⟩

theorem front_finite (h : ℝ) : volume (front h) < ⊤ :=
  lt_of_le_of_lt (measure_mono (front_in h)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem front_area (ph : 0 ≤ h) : volume.real (front h) ≤ 2*h^2 := by
  refine (measureReal_mono (front_in h)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).trans ?_
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    sub_zero,max_eq_left ph,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

theorem front_le (ht : h ≤ T) : volume.restrict (front h) ≤ Planar.slab T := by
  have eq : Planar.slab T = volume.restrict (Ioc 0 T ×ˢ (univ : Set ℝ)) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [eq]
  apply Measure.restrict_mono_set
  intro z hz
  exact ⟨⟨hz.1.1,hz.1.2.trans ht⟩,mem_univ _⟩

variable {g k : Densities} {A : ℝ}

def distance (g k : Densities) (L : ℝ) (i : Fin 6) (z : ℝ × ℝ) :=
  ∫ p in closedBall (0:Space) L, |g i z p - k i z p|

theorem distance_int (a : PhaseBox C g) (b : PhaseBox A k) (L h : ℝ) (i : Fin 6) :
    IntegrableOn (distance g k L i) (front h) ∧
      (∫ z in front h, distance g k L i z) = phaseError g k i h L := by
  have j := ((phase_int a i h L).sub (phase_int b i h L)).abs
  rw [Measure.volume_eq_prod,fanRegion,← Measure.prod_restrict] at j
  refine ⟨j.integral_prod_left,?_⟩
  conv_rhs => rw [phaseError,Measure.volume_eq_prod,fanRegion,← Measure.prod_restrict]
  exact (integral_prod _ j).symm

def overall (g k : Densities) (L : ℝ) (z : ℝ × ℝ) := ∑ i, distance g k L i z

theorem overall_int (a : PhaseBox C g) (b : PhaseBox A k) (L h : ℝ) :
    IntegrableOn (overall g k L) (front h) ∧
      (∫ z in front h, overall g k L z) = ∑ i, phaseError g k i h L := by
  have f (i : Fin 6) (_ : i ∈ Finset.univ) := (distance_int a b L h i).1.integrable
  refine ⟨integrable_finsetSum _ f,?_⟩
  unfold overall
  rw [integral_finsetSum _ f]
  exact Finset.sum_congr rfl fun i _ => (distance_int a b L h i).2

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
