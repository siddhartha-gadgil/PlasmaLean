/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityIntegral
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRegional

/-! # Packing the surviving bulk and the current sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}


open MeteredRun PhaseData GraphMetric.Dilation
open Cuts (regular_core common_tube)

/-- Fixed geometric constants are chosen before the perturbation size.
In model length units the two relevant counts are cubic and quadratic. -/
theorem geometry (v : TraceVacuum l j A₀ B₀ D₀ E₀) :
    ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ ∀ᶠ Λ : ℝ in atTop,
      0 < Λ ∧ packing (scaledOuter v Λ) ≤ K * Λ^3 ∧
      packing (collar v Λ 14) ≤ M * Λ^2 := by
  have g := regular_core v.dom.outer v.dom.co
  obtain ⟨M,pm,h⟩ := common_tube (regular_core v.dom.inner v.dom.ci) g Cuts.empty
    (by simp) v.dom.nested (show (0:ℝ) < 14 by norm_num)
  refine ⟨packing (core v.S v.w),M / volume.real (ball (0:Space) (1/4)),packing_nonneg _,
    div_nonneg pm.le ENNReal.toReal_nonneg,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with Λ e pl
  obtain ⟨bad,b⟩ := e
  have sub : collar v Λ 14 ⊆ bad := by
    rw [collar,cthickening_union]
    exact union_subset b.inner b.outer
  refine ⟨pl,?_,?_⟩
  · unfold packing scaledOuter
    rw [volume_scale pl g.op.measurableSet]
    exact le_of_eq (by ring)
  unfold packing
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((measureReal_mono sub b.finite).trans b.size)
    ENNReal.toReal_nonneg

/-- A unit ball centred in the interface neighbourhood lies in its
one-unit enlargement. -/
theorem sheet_pack (v : TraceVacuum l j A₀ B₀ D₀ E₀) (pl : 0 < Λ) :
    ∃ F, Cover (collar v Λ 14) (collar v Λ 14 \ collar v Λ 13) F := by
  apply pack (collar_compact v pl 14).measure_lt_top.ne
  intro b hb z hz
  have a : b ∈ collar v Λ 13 := by_contra fun h => hb.2 ⟨hb.1,h⟩
  have g : z ∈ cthickening 1 (collar v Λ 13) :=
    mem_cthickening_of_dist_le _ b _ _ a (mem_ball.mp hz).le
  unfold collar at g ⊢
  have h := cthickening_cthickening_subset (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 13) _ g
  rw [show (1:ℝ)+13 = 14 by norm_num] at h
  exact h

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
