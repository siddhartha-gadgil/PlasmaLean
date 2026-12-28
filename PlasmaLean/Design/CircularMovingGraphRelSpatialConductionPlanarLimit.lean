/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarStrong

/-! # Quadratic-time strong limit for the self-consistent nonlinear column -/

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

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ} {α ε : ℝ}

/-- Any prescribed small linear coefficient on the fan area can be
obtained at the cost of a possibly large cubic coefficient. -/
theorem strong_bound (a : Launch l L) (b : Launch r₀ L)
    (rate : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α) :
    ∃ A : ℝ, ∀ η : ℝ, 0 < η → ∃ B : ℝ,
      ∀ h : ℝ, 0 < h → 4*h ≤ T → 8*h ≤ Z →
        phaseError (linePhase r.b r.g) (ballistic l r₀) i h L ≤ A*η*h^2 + B*h^3 := by
  let U := |L|+1
  let R := 3*U
  have u : 0 < U := by unfold U; positivity
  have reach : L < U := by unfold U; linarith [le_abs_self L]
  have wide : 2*U < R := by unfold R; linarith
  obtain ⟨J,d⟩ := ballistic_box l r₀
  refine ⟨2*volume.real (ball (0:Space) R) * (r.C+J) + 24*mass R / floor,?_⟩
  intro η pη
  obtain ⟨f,K,_,lab,tot⟩ := budget_total r a b rate pa u wide reach (sq_pos_of_pos pη)
  refine ⟨K / (floor * η),?_⟩
  intro h ph ht hz
  obtain ⟨j,price⟩ := tot h ph ht hz
  have x := strong_price r d ph (sq_pos_of_pos pη) pη hz ht (by linarith : L < R) lab j
  apply x.trans
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right price
    (mul_pos floor_pos pη).le)).trans
  exact le_of_eq (by have := floor_pos; field_simp; ring)

private theorem choose_small (A : ℝ) {ε : ℝ} (pe : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h ≤ η → A*h < ε/2 := by
  refine ⟨ε/(2*(|A|+1)),by positivity,?_⟩
  intro h ph cap
  have s := (le_div_iff₀ (by positivity : 0 < 2*(|A|+1))).mp cap
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) ph.le]

/-- The normalized L¹ discrepancy actually tends to zero. The planar
solution includes the reaction source, singular angular diffusion,
and the driven fields. No continuity across the fan is assumed. -/
theorem strong_limit (a : Launch l L) (b : Launch r₀ L)
    (rate : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α)
    (pt : 0 < T) (pz : 0 < Z) :
    Tendsto (fun h : ℝ => phaseError (linePhase r.b r.g) (ballistic l r₀) i h L / h^2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,fa⟩ := strong_bound r a b rate pa
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pe
  obtain ⟨η,pη,y⟩ := choose_small A pe
  obtain ⟨B,fb⟩ := fa η pη
  obtain ⟨δ,pδ,q⟩ := choose_small B pe
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < T/4 by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < Z/8 by positivity))]
      with h ph hd ht hz
  change 0 < h at ph
  change h < δ at hd
  change h < T/4 at ht
  change h < Z/8 at hz
  have p : 0 ≤ phaseError (linePhase r.b r.g) (ballistic l r₀) i h L :=
    integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg p (sq_nonneg _)),
    div_lt_iff₀ (sq_pos_of_pos ph)]
  apply (fb h ph (by linarith) (by linarith)).trans_lt
  have v : A*η+B*h < ε := by linarith [y η pη le_rfl,q h ph hd.le]
  linear_combination h^2 * v

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
