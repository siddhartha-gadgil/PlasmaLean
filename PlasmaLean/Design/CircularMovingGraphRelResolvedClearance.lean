/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedQuiet

/-! # A common open protected region at all kinetic times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open LaunchStress

variable {r : ℝ}

theorem shield_far (p : 0 < r) (a : W ⊆ thickening (r/2) (faces v))
    (l : 0 < Λ) (m : w/Λ ≤ r/2) (k : 24/Λ ≤ r/2) :
    expand Λ (cthickening r (faces v))ᶜ ⊆ shield v W w Λ := by
  have i : expand Λ W ⊆ thickening (r/2 * Λ) (expand Λ (faces v)) := by
    rw [expand_layer l,mul_div_cancel_right₀ _ l.ne']
    exact preimage_mono a
  have f : modified v W w Λ ⊆ cthickening (r/2 * Λ) (expand Λ (faces v)) :=
    union_subset (closure_minimal (i.trans (thickening_subset_cthickening _ _))
      isClosed_cthickening) (cthickening_mono ((div_le_iff₀ l).mp m) _)
  have g : 23 + r/2*Λ < r*Λ := by linarith only [(div_le_iff₀ l).mp k]
  intro x hx h
  have j := cthickening_cthickening_subset (by norm_num : (0:ℝ) ≤ 23)
    (by positivity : 0 ≤ r/2*Λ) _ (cthickening_subset_of_subset 23 f h)
  have u := cthickening_subset_thickening' (mul_pos p l) g _ j
  rw [expand_layer l,mul_div_cancel_right₀ _ l.ne'] at u
  exact hx (thickening_subset_cthickening _ _ u)

theorem shield_contains (p : 0 < r) (h : W ⊆ thickening (r/2) (faces v)) (w : ℝ) :
    ∀ᶠ Λ in atTop, 0 < Λ ∧ expand Λ (quiet v r) ⊆ shieldInner v W w Λ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),shrink w (half_pos p),
    shrink 24 (half_pos p)] with Λ l m k
  exact ⟨l,fun _ i => ⟨i.1,shield_far p h l m k i.2⟩⟩

/-- The full closed larger cell and both embedded tori are protected
simultaneously, on a collar independent of the kinetic data. -/
structure ToriClear (v : Device τ β) (W : Set Space) (w Λ : ℝ) : Prop where
  first : range (torusMap (Λ • v.pair.R) (Λ • v.pair.z)) ⊆ shieldInner v W w Λ
  second : range (torusMap (Λ • v.pair.S) (Λ • v.pair.w)) ⊆ shieldInner v W w Λ
  inner : expand Λ (closure (core v.pair.S v.pair.w)) ⊆ shieldInner v W w Λ

theorem tori_clear (p : 0 < r) (pr : Protected v r)
    (h : W ⊆ thickening (r/2) (faces v)) (w : ℝ) :
    ∀ᶠ Λ in atTop, ToriClear v W w Λ := by
  filter_upwards [shield_contains p h w] with Λ i
  have scaled {R z : ℝ → ℝ → ℝ} (m : range (torusMap R z) ⊆ quiet v r) :
      range (torusMap (Λ • R) (Λ • z)) ⊆ shieldInner v W w Λ := by
    rw [range_dilate]
    exact image_subset_iff.mpr fun _ y => i.2 ((expand_mem i.1).mpr (m y))
  exact ⟨scaled pr.first,scaled pr.second,fun _ k => i.2 (pr.inner k)⟩

theorem clear_layers (v : Device τ β) :
    ∃ r > (0:ℝ), ∀ W ⊆ thickening r (faces v), ∀ w : ℝ, ∀ᶠ Λ in atTop,
      ToriClear v W w Λ := by
  obtain ⟨r,p,t⟩ := protection v
  exact ⟨r/2,half_pos p,fun _ h w => tori_clear p (t r ⟨p,le_rfl⟩) h w⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
