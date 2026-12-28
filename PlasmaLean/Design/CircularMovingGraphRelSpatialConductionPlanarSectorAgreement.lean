/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSmall

/-! # Agreement of the normal current through quadratic order -/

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

theorem paired_error_limit (r : Realization T e M P D Z L d par angle H l r₀)
    (s : Realization T e M P D Z L d par angle H' l r₀)
    (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ t, 0 < t → angle i t = α/t^3)
    (pz : 0 < Z) :
    (∀ h, IntegrableOn (pairedError r s) (front h)) ∧
    Tendsto (fun h : ℝ => (∫ z in front h, pairedError r s z)/h^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,v⟩ := ballistic_box l r₀
  have u (h) := (overall_int r.solution.bounds.phase v L h).1
  have w (h) := (overall_int s.solution.bounds.phase v L h).1
  refine ⟨fun h => (u h).add (w h),?_⟩
  have n := (overall_limit r a b law pz).add (overall_limit s a b law pz)
  rw [add_zero] at n
  simp_rw [pairedError,fun h => integral_add (u h) (w h),add_div]
  exact n

theorem CommonExterior.component (m : CommonExterior r s)
    (u : Untouched r) (v : Untouched s) (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ t, 0 < t → angle i t = α/t^3)
    (pz : 0 < Z) (ten : T ≤ 10) (i : Fin 6) :
    Tendsto (fun h : ℝ => (prefixIntegral (sectionMean (normalTerm r i)) h -
      prefixIntegral (sectionMean (normalTerm s i)) h)/h^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,A,C,pa,pc,f⟩ := normal_remainder r s a b ten i
  obtain ⟨g,t⟩ := paired_error_limit r s a b law pz
  have z := fan_small (Y:=fun z => normalTerm r i z - normalTerm s i z)
    r.pt pa pc (normal_tail_data r i) (scatter_int (normalSpeed_smooth L i) i r.sing) g t f
  apply z.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r.pt)] with h ht
  rw [(m.localized u v a b i (show h < T from ht).le).2]

/-- The incident fields can be unrelated at the two points. For
identical radial launches and equal unperturbed exteriors, their
normal-current difference is o(t²), including the scattering,
reaction and self-consistent Maxwell force terms. -/
theorem CommonExterior.normal_agreement (m : CommonExterior r s)
    (u : Untouched r) (v : Untouched s) (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ t, 0 < t → angle i t = α/t^3)
    (pz : 0 < Z) (ten : T ≤ 10) :
    Tendsto (fun h : ℝ => (normalTrace r h - normalTrace s h)/h^2)
      (𝓝[>] 0) (𝓝 0) := by
  have t (i : Fin 6) := (m.component u v a b law pz ten i).const_mul (charges e i)
  simp only [normalTrace,← Finset.sum_sub_distrib,← mul_sub,Finset.sum_div,mul_div_assoc]
  simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => t i)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
