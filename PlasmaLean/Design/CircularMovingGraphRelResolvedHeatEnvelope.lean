/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatGap

/-! # A common physical support for the measured smooth family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}

/-- No upper bound on currents, radiation or particle counts outside D
is needed. All populations vanish identically there for each time. -/
structure Envelope (v : Device τ β) (Λ : ℝ) (D : Set Space) (U : ℝ → Space → Cell) : Prop where
  compact : IsCompact D
  isolated : Isolated D (vesselSI v Λ)
  vanish : ∀ t ∈ Icc (0:ℝ) 10, ∀ z ∉ D, U t (Spatial.back z) = 0

theorem faces_sub (v : Device τ β) : faces v ⊆ closure (outsideRegion v) :=
  union_subset (frontier_subset_closure.trans (closure_mono v.v.dom.nested)) frontier_subset_closure

theorem outside_installation (p : 0 < ρ) (a : W ⊆ thickening (ρ/2) (faces v))
    (l : 0 < Λ) (m : w/Λ ≤ ρ/2) (k : 24/Λ ≤ ρ/2)
    {z : Space} (j : z ∉ installation v ρ Λ) :
    Spatial.back z ∈ shield v W w Λ ∧ Spatial.back z ∉ scaledOuter v.v Λ := by
  change Dilation.back (SI.light*Λ) z ∉ cthickening ρ (closure (outsideRegion v)) at j
  have h : Dilation.back (SI.light*Λ) z = Λ⁻¹ • Spatial.back z := by
    rw [Spatial.back,Dilation.back,mul_inv_rev,smul_smul]
  rw [h] at j
  refine ⟨shield_far p a l m k ?_,fun i => j (self_subset_cthickening _ (subset_closure i))⟩
  exact fun y => j (cthickening_subset_of_subset _ (faces_sub v) y)

/-- The installed region and wall gap precede the preparation,
scattering rates and selection of a measured solution. -/
theorem envelope (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening (ρ/2) (faces v), ∀ w : ℝ, ∀ᶠ Λ in atTop,
      ∀ {c ε L M F : ℝ} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
        {u : Traces v} {J : Gaps u} {b : Family J x (chargeUnit ε) M 10}
        {hi : Rel.Collision.A+7000 ≤ F}
        {U : ℝ → Space → Cell} {S₀ : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
        {d : BalancedPulse b W S₀ w Λ L F hi rate}, d.Preserved y U →
          Envelope v Λ (installation v ρ Λ) U := by
  obtain ⟨ρ,p,q⟩ := isolate v
  refine ⟨ρ,p,?_⟩
  intro W a w
  filter_upwards [q,eventually_gt_atTop (0:ℝ),LaunchStress.shrink w (half_pos p),
    LaunchStress.shrink 24 (half_pos p)] with Λ s l m k c ε L M F x y u J b hi U S₀ rate d h
  refine ⟨install_compact v ρ l,s,?_⟩
  intro t ht z j
  obtain ⟨i,o⟩ := outside_installation p a l m k j
  have n : Spatial.back z ∉ scaledInner v.v Λ :=
    mt (fun a => show Spatial.back z ∈ scaledOuter v.v Λ from v.v.dom.nested a) o
  rw [h.cells t ht i,unmixed,ite_eq_right n,ite_eq_right o]

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
