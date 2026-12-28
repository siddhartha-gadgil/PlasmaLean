/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAllCuts

/-! # Exact agreement on small cuts from a protected initial region -/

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

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

open CompleteRun

/-- The selected cuts are fixed before choosing the perturbation.
The condition concerns only the past neighborhoods of one such cut. -/
def Guard (q : Survey v W B d D Λ) (η : ℝ)
    (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol) :=
  ∀ z : Space, SI.light • z ∈ q.Z η → Protected r z

theorem guard_of_launch {η : ℝ} {w w' : Total} {u₀ : MaxwellGroup.State}
    (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (l : ∀ n, (r.run n).w = w')
    (fixed : ∀ᵐ z ∂ν, z.1 ∈ thickening 12 ((fun w : Space => SI.light • w) ⁻¹' q.Z η) →
      w' z = w z) :
    Guard q η r := by
  intro z hz
  refine protected_of_launch init l ?_
  filter_upwards [fixed] with w h a
  exact h (mem_thickening_iff.mpr ⟨z,hz,a⟩)

/-- Compact interior protection stays clear of both current sheets
after dilation by any sufficiently large scale. -/
theorem clear_buffer (b : Regular B) (inside : closure B ⊆ core v.R v.z) :
    ∀ᶠ Λ : ℝ in atTop, ∀ z ∈ Dilation.back Λ ⁻¹' B,
      z ∈ scaledInner v Λ ∧
      z ∉ cthickening 13 (frontier (scaledInner v Λ)) ∧
      z ∉ cthickening 13 (frontier (scaledOuter v Λ)) := by
  obtain ⟨r,p,h⟩ := b.bd.isCompact_closure.exists_cthickening_subset_open v.dom.oi inside
  rw [cthickening_closure] at h
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (13/r)] with Λ pl l z hz
  have a : cthickening (Λ*r) (Dilation.back Λ ⁻¹' B) ⊆ scaledInner v Λ := by
    rw [Operation.closed_scale pl]
    exact preimage_mono h
  have n : z ∉ cthickening 13 (scaledInner v Λ)ᶜ := by
    intro e
    have d : 13 < Λ*r := (div_lt_iff₀ p).mp l
    obtain ⟨w,y,g⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (mul_pos pl p) d _ e)
    exact y (a (mem_cthickening_of_dist_le _ z _ _ hz ((dist_comm z w) ▸ g.le)))
  have sub : scaledInner v Λ ⊆ scaledOuter v Λ := preimage_mono v.dom.nested
  have m := far_frontier (Subset.refl _) n
  have o := far_frontier (compl_subset_compl.mpr sub) n
  rw [frontier_compl] at m o
  exact ⟨a (self_subset_cthickening _ hz),m,o⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
