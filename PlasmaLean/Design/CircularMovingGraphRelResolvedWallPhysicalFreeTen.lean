/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaunch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteSpan

/-! # Rapid charged scattering continues every prepared fixed launch for ten seconds -/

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
open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
open SheetRun
open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)

variable {τ β e T P₀ R N Q L S A : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    {α : ℕ → Fin 6 → ℝ}

open Mollifier Pulse.Spatial
namespace WallPhysical
variable {c M : ℝ} {u : Traces v} {J : Gaps u} {x : Zone v.a c 1}
    {W : Set Space} {D : ℝ → Ray.MatrixField}

/-- A single cap for all charged scattering rates and for all length scales.
The lower threshold H can depend on the loaded device. No geometric
clearance, interior homogeneity, or angular control on the neutron is needed
beyond nonnegativity. The observed fields agree at every physical time. -/
theorem fixed_ten (b : Family J x e M 10) (pw : 0 < w) :
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {D : ℝ → Ray.MatrixField} (d : Loaded b W D w Λ),
    ∃ H > (0:ℝ), ∃ K ≥ (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, charges e i ≠ 0 → H ≤ α i) →
      ∃ r : d.Evolution L hi α, ∃ o : Observed univ (field v d.width d.length)
        (v.H ∘ Dilation.back Λ) r.J K, o.Every := by
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  obtain ⟨X,px,g⟩ := fixed_uniform bd pw (by norm_num : (0:ℝ) < 10)
    pq hq b.box e b.R
  let L₀ := b.Q+3 + 10*(‖charges e‖ * X)
  have q₀ : b.Q+2 < L₀ := by
    unfold L₀
    linarith [mul_nonneg (norm_nonneg (charges e)) px]
  refine ⟨L₀,q₀,?_⟩
  intro L l F f hi Λ W D d
  have q : b.Q < L := by linarith
  have slack : b.Q + 10*(‖charges e‖ * X) < L := by unfold L₀ at l; linarith
  obtain ⟨cut,k,prior⟩ := g L (q₀.trans_le l) F hi
  obtain ⟨H,h,a,t,span⟩ := (prior d.length).rapid_span px slack bd q pq hq d.profile.data.total
  obtain ⟨K,j,obs⟩ := (prior d.length).free_observed bd k
  refine ⟨H,h,K,j,fun α n r => ?_⟩
  have p := lt_min t (k α n)
  obtain ⟨y⟩ := d.extract (hi:=hi) n q f p (fun u v b =>
    span α n r u v (le_min_iff.mp b).1 v (le_min_iff.mp b).1 (le_min_iff.mp b).2)
  exact ⟨y,obs n y univ⟩

end WallPhysical

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
