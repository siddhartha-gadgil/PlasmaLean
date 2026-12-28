/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorExterior

/-! # The difference of normal currents is driven only by the open fan -/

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


variable {H' : ℝ → Space}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {s : Realization T e M P D Z L d par angle H' l r₀}

theorem CommonExterior.localized (m : CommonExterior r s)
    (u : Untouched r) (v : Untouched s) (a : Launch l L) (b : Launch r₀ L)
    (i : Fin 6) (hh : h ≤ T) :
    IntegrableOn (fun z => normalTerm r i z - normalTerm s i z) (front h) ∧
    prefixIntegral (sectionMean (normalTerm r i)) h -
      prefixIntegral (sectionMean (normalTerm s i)) h =
      ∫ z in front h, (normalTerm r i z - normalTerm s i z) := by
  have k : Planar.slab h ≤ Planar.slab T :=
    Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hh)) le_rfl
  have left := (normal_law r a b i).source.mono_measure k
  have right := (normal_law s a b i).source.mono_measure k
  let f z := normalTerm r i z - normalTerm s i z
  have j : Integrable f (Planar.slab h) := left.sub right
  have eq : f =ᵐ[Planar.slab h] (front h).indicator f := by
    filter_upwards [Line.slab_interior h,off_characteristics h,ae_mono k (m.term u v i)]
      with z hz n l
    rcases n.lt_or_gt with c|c
    · exact (indicator_of_mem (show z ∈ front h from ⟨⟨hz.1,hz.2.le⟩,abs_lt.mp c⟩) f).symm
    rw [indicator_of_notMem (show z ∉ front h from fun b => c.not_ge (abs_lt.mpr b.2).le)]
    exact sub_eq_zero.mpr (l c)
  refine ⟨j.mono_measure ?_,?_⟩
  · rw [← slab_front]
    exact Measure.restrict_le_self
  change (∫ t in Ioc 0 h, ∫ y, normalTerm r i (t,y)) -
    (∫ t in Ioc 0 h, ∫ y, normalTerm s i (t,y)) = _
  erw [← integral_prod _ left,← integral_prod _ right,← integral_sub left right,
    integral_congr_ae eq,integral_indicator (front_meas h),slab_front]

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


theorem interior_common
    (u : Realization T e M P D Z L w.a.p par angle H (plasmaSeed x e) (plasmaSeed y e))
    (v : Realization T e M P D Z L w.a.p par angle H' (plasmaSeed x e) (plasmaSeed y e))
    (p : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (ten : T ≤ 10) : CommonExterior u v := by
  have h : 0 < Z := by linarith
  filter_upwards [u.left_plasma_to ten hc hq cap p.inner h,
    v.left_plasma_to ten hc hq cap p.inner h,u.right_plasma_to ten hc hq cap p.outer,
    v.right_plasma_to ten hc hq cap p.outer,Line.slab_interior T] with z a b l r t lo hi
  by_cases k : z.2 < 0
  · rw [abs_of_neg k] at lo hi
    exact (a (by linarith [t.2]) (by linarith)).1.trans
      (b (by linarith [t.2]) (by linarith)).1.symm
  rw [abs_of_nonneg (not_lt.mp k)] at lo hi
  exact (l lo (by linarith [t.2])).1.trans (r lo (by linarith [t.2])).1.symm

theorem vacuum_common
    (u : Realization T e M P D Z L w.a.p par angle H
      (plasmaSeed y e) (vacuumSeed (charges e)))
    (v : Realization T e M P D Z L w.a.p par angle H'
      (plasmaSeed y e) (vacuumSeed (charges e)))
    (p : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (ten : T ≤ 10) : CommonExterior u v := by
  have h : 0 < Z := by linarith
  filter_upwards [u.left_plasma_to ten hc hq cap p.outer h,
    v.left_plasma_to ten hc hq cap p.outer h,u.right_vacuum,v.right_vacuum,
    Line.slab_interior T] with z a b l r t lo hi
  by_cases k : z.2 < 0
  · rw [abs_of_neg k] at lo hi
    exact (a (by linarith [t.2]) (by linarith)).1.trans
      (b (by linarith [t.2]) (by linarith)).1.symm
  rw [abs_of_nonneg (not_lt.mp k)] at lo hi
  exact (l lo (by linarith [t.2])).1.trans (r lo (by linarith [t.2])).1.symm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
