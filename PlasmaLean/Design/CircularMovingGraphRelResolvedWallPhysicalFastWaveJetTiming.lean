/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetClock

/-! # Nonzero measured quartic response on one device at and near zero rates -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


/-- At the actual launch the coefficient is strictly positive in every
polarization on any measurable window containing a prescribed cold rim. -/
theorem polarized_limit (r : Physical d L hi α K) (m : b.Q ≤ L)
    (h : ∀ i, 0 ≤ α i) (q : 0 < δ) (g : MeasurableSet D)
    (k : Sensor.rim v w Λ δ ⊆ D) (n : ‖e‖ = 1) :
    let U := coefficient r (α 0) (α 2)
    0 < Sensor.price D e U ∧ Sensor.price D e U ≤ totalPrice U ∧
    Tendsto (fun t => polarized r D e t / t^4) (𝓝[>] 0) (𝓝 (Sensor.price D e U)) ∧
    Tendsto (fun t => totalJoules r t / t^4) (𝓝[>] 0) (𝓝 (totalPrice U)) := by
  obtain ⟨p,u,j⟩ := common_floor r m q
  exact ⟨u.trans_le (j r D k e n _ (h 0) _ (h 2)),oriented_cheaper D e r n _ _,
    quartic_limit D e r m h g⟩

/-- One exposure threshold before every pulse. The total-energy statement
covers an unbounded quadrant. The simultaneous polarization statement
covers every bounded range of the two active rates. The remaining four
rates have no fixed upper bounds. -/
theorem clock (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    {B : ℝ} (j : 0 ≤ B) (q : 0 < δ) (y : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ m > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
      let U := coefficient r (α 0) (α 2)
      let T := c/Angular.six α
      m*(1+α 0+α 2)^2 ≤ totalPrice U ∧
      Tritium.Fits (totalJoules r) (totalPrice U) η T ∧
      ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 →
      m ≤ Sensor.price D e U ∧
      (α 0+α 2 ≤ B → Tritium.Fits (polarized r D e) (Sensor.price D e U) η T) := by
  obtain ⟨m,jm,h⟩ := total_floor r₀ p
  obtain ⟨n,jn,k⟩ := common_floor r₀ p q
  have f : 0 < (1+B)^2 := by positivity
  obtain ⟨c,g,G⟩ := relative_clock r₀ p (lt_min jm (div_pos jn f)) y
  refine ⟨c,g,min m n,lt_min jm jn,?_⟩
  intro α l K r U T
  have z := h r _ (l 0) _ (l 2)
  have w := G α l r
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans z,
    w.1 ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans z),?_⟩
  intro D g i e u
  have b := k r D i e u _ (l 0) _ (l 2)
  refine ⟨(min_le_right _ _).trans b,fun x => w.2 D g e u ?_⟩
  have a : 0 ≤ 1+α 0+α 2 := add_nonneg (add_nonneg zero_le_one (l 0)) (l 2)
  have r : 1+α 0+α 2 ≤ 1+B := by rw [add_assoc]; exact add_le_add_right x _
  exact le_trans (mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ a r 2)
    (sq_nonneg _) (div_pos jn f).le) ((div_mul_cancel₀ n f.ne').trans_le b)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
