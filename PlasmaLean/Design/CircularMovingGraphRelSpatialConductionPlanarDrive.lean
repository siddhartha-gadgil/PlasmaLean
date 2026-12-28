/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDecompose

/-! # Full generator for the transverse current in the nonlinear kinetic fan -/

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

private theorem signed_limit {F : ℝ × ℝ → ℝ}
    (v : Tendsto (fun h : ℝ => (∫ z in front h, |F z|) / h^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => (∫ z in front h, F z) / h^2) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ v
  intro h
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg h)]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg _)

def reagent (d : Calibrated) (par : Parameters) (L : ℝ) (g : Densities)
    (i : Fin 6) (z : ℝ × ℝ) :=
  sourceMoment d par (place i (testVelocity L i)) (cellsOf L g z)

def drive (d : Calibrated) (par : Parameters) (e L : ℝ) (angle : Fin 6 → ℝ → ℝ)
    (H : ℝ → Space) (g : Densities) (h : ℝ) :=
  ∑ i : Fin 6, charges e i *
    ((∫ z in front h, generator e L angle H g i z) +
      (∫ z in front h, reagent d par L g i z))

variable (r : Realization T e M P D Z L d par angle H l r₀)

theorem others_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3) (pz : 0 < Z) :
    let g := linePhase r.b r.g
    Tendsto (fun h : ℝ => ∑ i : Fin 6, charges e i *
      (((∫ z in front h, moment g L i (scatter angle i (testVelocity L i)) z) / h^2) +
        (∫ z in front h, reagent d par L g i z) / h^2)) (𝓝[>] 0) (𝓝 0) := by
  intro g
  have v (i : Fin 6) :
      Tendsto (fun h : ℝ => charges e i *
        (((∫ z in front h, moment g L i (scatter angle i (testVelocity L i)) z) / h^2) +
          (∫ z in front h, reagent d par L g i z) / h^2)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨α,p,m⟩ := law i
    have t := signed_limit (scatter_limit r a b m p pz (velocity_smooth L i) (velocity_odd L i))
    have u := signed_limit (reaction_limit r a b law pz i (velocity_smooth L i).continuous
      (velocity_compact L i) (velocity_odd L i))
    have k := (t.add u).const_mul (charges e i)
    rw [add_zero,mul_zero] at k
    exact k
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => v i)

/-- Summed over the six species with their charges, the full right-hand side of
the compactly tested transverse velocity equation has exactly the same
leading coefficient as free streaming in the source-free Maxwell fan.
Spatial transport remains on the left-hand side of that equation. -/
theorem drive_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ s, 0 < s → angle i s = α/s^3)
    (pz : 0 < Z) {X Y : Space} (s : ∀ x, H x = if x < 0 then X else Y) :
    Tendsto (fun h : ℝ => drive d par e L angle H (linePhase r.b r.g) h / h^2)
      (𝓝[>] 0) (𝓝 (seedImpulse l true X Y 1 + seedImpulse r₀ false X Y 1)) := by
  have v := (force_limit r a b law pz s).add (others_limit r a b law pz)
  rw [add_zero] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with h ph
  change 0 < h at ph
  rw [forceTotal,drive,Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(generator_front r i ph.le).2]
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
