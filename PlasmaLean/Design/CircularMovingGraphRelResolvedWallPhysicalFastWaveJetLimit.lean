/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveCoefficient

/-! # Joint limits with small and vanishing angular rates -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

/-- The deuterium and electron rates need only have finite limits. All
other rates can vary on any scale with vanishing exposure. -/
theorem joint {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {p q : ℝ} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (pos : ∀ᶠ i in f, 0 < T i)
    (small : Tendsto (fun i => Angular.six (A i) * T i) f (𝓝 0))
    (u : Tendsto (fun i => A i 0) f (𝓝 p))
    (v₁ : Tendsto (fun i => A i 2) f (𝓝 q)) :
    Tendsto (fun i => (T i^2)⁻¹ • (actual (r i) (T i) - field v d.width d.length))
      f (𝓝 (jet r₀ p q)) := by
  have j : Tendsto (fun i => jet (r i) (A i 0) (A i 2)) f (𝓝 (jet r₀ p q)) := by
    have z : Tendsto (fun i => jet r₀ (A i 0) (A i 2)) f (𝓝 (jet r₀ p q)) :=
      ((((u.smul tendsto_const_nhds).add
        (v₁.smul tendsto_const_nhds)).add_const _).const_smul _)
    exact z.congr' <| Eventually.of_forall fun i => by dsimp only; rw [intrinsic r₀ (r i)]
  have e : Tendsto (fun i => jetError (r i) (T i)) f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ l
    let P := |1+p+q| + 1
    have a : 0 < P := by unfold P; positivity
    have b := ((u.const_add 1).add v₁).eventually
      (gt_mem_nhds (show 1+p+q < P from (le_abs_self _).trans_lt (lt_add_one _)))
    obtain ⟨c,g,k⟩ := approximation r₀ m (div_pos l a)
    filter_upwards [pos,small.eventually (gt_mem_nhds g.1),b] with i hi ht y
    rw [dist_zero_right]
    exact (k _ (h i) (r i) _ hi ht.le).trans_lt
      ((mul_lt_mul_of_pos_left y (div_pos l a)).trans_eq (div_mul_cancel₀ _ a.ne'))
  simpa only [jetError,sub_add_cancel,zero_add] using e.add j

theorem fixed_limit (r : Physical d L hi α K) (m : b.Q ≤ L) (h : ∀ i, 0 ≤ α i) :
    Tendsto (fun t => (t^2)⁻¹ • (actual r t - field v d.width d.length))
      (𝓝[>] 0) (𝓝 (jet r (α 0) (α 2))) := by
  have z : Tendsto (fun t : ℝ => Angular.six α*t) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← mul_zero (Angular.six α)]
    exact tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact joint (T:=id) r m (fun _ => r) (fun _ => h) eventually_mem_nhdsWithin z
    tendsto_const_nhds tendsto_const_nhds

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
