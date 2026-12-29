/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorCount

/-! # Uniform control of source errors by reciprocal device size -/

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
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)


theorem scaled_exposure (K : ℝ) (k : 0 ≤ K) :
    ∃ B ≥ 0, ∀ᶠ D in atTop,
      3*K*exposure d D ≤ bulk d D/2 ∧
      4*(3*K*exposure d D) / bulk d D ≤ B/D := by
  have l := light_pos
  obtain ⟨M,m,h⟩ := Conduction.PlanarResponse.Opening.collar_volume d
    (show 0 ≤ SI.light*13 by positivity)
  have bp := bulk_pos d (show (0:ℝ) < 1 by norm_num)
  refine ⟨12*K*M/bulk d 1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ),
    relative_error d K (show (0:ℝ) < 1/2 by norm_num)] with D a p w
  constructor
  · rw [div_eq_mul_one_div,mul_comm (bulk d D)]
    exact w
  calc
    _ ≤ 4*(3*K*(D^2*M)) / bulk d D := by
      have b := bulk_pos d p
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left a (by positivity)) (by norm_num)) b.le
    _ = _ := by rw [bulk_scale]; field_simp; ring

/-- The same constant controls every pulse time, every branch of the run,
and every sufficiently large dilation. -/
theorem source_accuracy (hc : P.c = c) (hq : P.q = 0.01) :
    ∃ B ≥ 0, ∀ᶠ Λ in atTop, 0 < Λ ∧ B/(SI.light*Λ) ≤ 0.00000004 ∧
      ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol, ∀ t ∈ Retain.I,
      |reading r (Operation.events d.a.p P) t / initial r -
        (coreWeight d*x.control.r.rate t + (1-coreWeight d)*y.control.r.rate t)| ≤
        B/(SI.light*Λ) := by
  obtain ⟨B,p,u⟩ := scaled_exposure (d:=d) (eventBound P N L)
    (le_trans zero_le_one unit_le_eventBound)
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop := tendsto_id.const_mul_atTop light_pos
  refine ⟨B,p,?_⟩
  have a := ((tendsto_const_nhds (x:=B)).div_atTop l).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 0.00000004))
  filter_upwards [l.eventually u,eventually_gt_atTop 0,a] with Λ h pl e
  exact ⟨pl,e.le,fun r _ ht => (relative_rate r pl hc hq h.1 ht).trans h.2⟩

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
