/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarUntouched

/-! # Localizing the weak transverse momentum balance to the light cone -/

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

theorem off_characteristics (T : ℝ) : ∀ᵐ z ∂Planar.slab T, |z.2| ≠ z.1 := by
  have m : MeasurableSet {z : ℝ × ℝ | |z.2| ≠ z.1} :=
    (measurableSet_eq_fun continuous_snd.abs.measurable measurable_fst).compl
  apply (Measure.ae_prod_iff_ae_ae m).mpr
  filter_upwards with t
  have n (y : ℝ) : ∀ᵐ x, x ≠ y := by rw [ae_iff]; simp
  filter_upwards [n t,n (-t)] with x a b
  show |x| ≠ t
  rcases le_total 0 x with u|u
  · rwa [abs_of_nonneg u]
  rw [abs_of_nonpos u]
  exact fun z => b (neg_eq_iff_eq_neg.mp z)

theorem slab_front (h : ℝ) :
    (Planar.slab h).restrict (front h) = volume.restrict (front h) := by
  have eq : Planar.slab h = volume.restrict (Ioc 0 h ×ˢ (univ : Set ℝ)) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [eq,Measure.restrict_restrict (front_meas h),inter_eq_left.mpr]
  exact fun _ hz => ⟨hz.1,mem_univ _⟩

variable (r : Realization T e M P D Z L d par angle H l r₀)

/-- Only the part of the exterior sampled by the instrument is needed. -/
def Untouched : Prop :=
  let g := linePhase r.b r.g
  let J := Kinetic.current e L g
  ∀ᵐ z ∂Planar.slab T, z.1 < |z.2| → |z.2| ≤ 12 →
    Round (cellsOf L g z) ∧ Line.electric H J z = 0 ∧ Line.magnetic H J z = H z.2

theorem local_speed (a : Untouched r) (ht : h ≤ T) (pulse : T ≤ 10) (i : Fin 6) :
    let g := linePhase r.b r.g
    speedTerm r i =ᵐ[Planar.slab h] (front h).indicator
      (fun z => generator e L angle H g i z + reagent d par L g i z) := by
  intro g
  have q : Planar.slab h ≤ Planar.slab T :=
    Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) le_rfl
  filter_upwards [Line.slab_interior h,off_characteristics h,
    ae_mono q r.solution.bounds.packed,ae_mono q a] with z hz m p k
  have eq : speedTerm r i z =
      integralTest (fun y => Kinetic.velocity y 2 * input L i y) (cellsOf L g z) *
        deriv instrument z.2 + (generator e L angle H g i z + reagent d par L g i z) *
          instrument z.2 := rfl
  rw [eq]
  rcases m.lt_or_gt with j|j
  · obtain ⟨u,v⟩ := instrument_flat (j.le.trans (hz.2.le.trans (ht.trans pulse)))
    rw [indicator_of_mem (show z ∈ front h from ⟨⟨hz.1,hz.2.le⟩,abs_lt.mp j⟩),
      u,v,mul_zero,zero_add,mul_one]
  have w : z ∉ front h := fun d => j.not_ge (abs_lt.mpr d.2).le
  rw [indicator_of_notMem w]
  by_cases y : |z.2| ≤ 12
  · obtain ⟨rd,l,b⟩ := k j y
    have n := generator_zero r.solution.bounds.phase r.sing i rd l
      (show Line.magnetic H (Kinetic.current e L g) z 2 = 0 by rw [b,r.tangent])
    have f := rd.flux i L
    have x := rd.reaction d p i (velocity_odd L i)
    change generator e L angle H g i z = 0 at n
    change reagent d par L g i z = 0 at x
    change integralTest (fun y => Kinetic.velocity y 2 * input L i y) (cellsOf L g z) = 0 at f
    rw [n,x,f]
    ring
  obtain ⟨u,v⟩ := instrument_off (not_le.mp y)
  rw [u,v,mul_zero,mul_zero,add_zero]

theorem local_state (a : Untouched r) (pulse : T ≤ 10) (i : Fin 6) :
    let g := linePhase r.b r.g
    Change.state L g (input L i) instrument =ᵐ[Planar.slab T]
      (fun z => (Ioo (-z.1) z.1).indicator
        (fun x => integralTest (input L i) (cellsOf L g (z.1,x))) z.2) := by
  intro g
  filter_upwards [Line.slab_interior T,off_characteristics T,a] with z hz m k
  rw [Change.state]
  rcases m.lt_or_gt with j|j
  · rw [indicator_of_mem (show z.2 ∈ Ioo (-z.1) z.1 from abs_lt.mp j),
      (instrument_flat (j.le.trans (hz.2.le.trans pulse))).1,mul_one]
  rw [indicator_of_notMem (show z.2 ∉ Ioo (-z.1) z.1 from fun h => j.not_ge (abs_lt.mpr h).le)]
  by_cases y : |z.2| ≤ 12
  · have f := (k j y).1.test i (velocity_odd L i)
    change integralTest (input L i) (cellsOf L g z) = 0 at f
    rw [f,zero_mul]
  rw [(instrument_off (not_le.mp y)).1,mul_zero]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
