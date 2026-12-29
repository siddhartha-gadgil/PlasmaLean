/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxVelocity

/-! # Bounding discarded velocity components by the local energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)


open CollarEnergy

theorem one_species (i : Fin 6) (t : ℝ) (z : Space) :
    (∫ p, r.cells t z (i,p) * Collision.H (masses i) p) ≤ cost r t z := by
  unfold CollarEnergy.cost CollarEnergy.density
  apply le_add_of_nonneg_of_le (by positivity)
  have f := (Every.particle_finite r.traces t).1 z
  rw [CollarEnergy.energy,integral_prod _ f,integral_count]
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  apply integral_nonneg_of_ae
  filter_upwards [species_ae (r.traces.box t z) j] with p hp
  exact mul_nonneg hp.1 (Collision.H_pos (masses_pos _) _).le

theorem cell_loss {η : ℝ} {w : Window} (c : Covers w (masses i) η) (p : 0 < η)
    (E z : Space) (t : ℝ) :
    |sample i (velocity (masses i) E) (r.cells t z) -
      sample i (w.component 0 (masses i) E) (r.cells t z)| ≤
      η * ‖E‖ * cost r t z := by
  have a := velocity_finite i E (r.cells t z)
  have b := sample_finite _ (w.component_compact 0 (masses i) E)
    (w.component_smooth 0 (masses_pos _) _).continuous (r.cells t z) i
  have k := Measure.ae_count_iff.mp ((Every.particle_finite r.traces t).1 z).prod_right_ae i
  unfold sample
  rw [← integral_sub a b,← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_species r i t z) (by positivity))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (k.const_mul _)
  filter_upwards [species_ae (r.traces.box t z) i] with y hy
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg hy.1,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (c.approx (masses_pos i) p E y) hy.1).trans_eq (by ring)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
