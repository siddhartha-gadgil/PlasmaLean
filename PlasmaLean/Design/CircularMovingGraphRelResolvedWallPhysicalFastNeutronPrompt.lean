/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronCapacity

/-! # Prompt release bound with lengths given in metres -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

/-- The unescaped portion of the internal production is at most 21.53
nanoseconds per metre times the regional rate ceiling. This is an
absolute count estimate in the same number units as the production. -/
theorem prompt (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (f : L ≤ F) (p : t ∈ Icc (0:ℝ) 10)
    (a : MeasurableSet A) (v₀ : volume A ≠ ⊤) (c : Convex ℝ A)
    {D : ℝ} (d₀ : 0 ≤ D)
    (b₀ : ∀ x ∈ A, ∀ y ∈ A, dist (SI.light • x) (SI.light • y) ≤ D) :
    let fired := fun t : ℝ => ∫ s in Ioc (0:ℝ) t, production r A s
    let lag := 21.53 / 10^9 * D
    exit r A (fun _ => 1) t ∈ Icc (fired (t-lag)) (fired t) ∧
    fired t - exit r A (fun _ => 1) t ∈ Icc (0:ℝ) (lag * (volume.real A * b.P.rate)) ∧
    exit r A (fun _ => 1) t - actual r A (fun _ => 1) false t =
      fired t - inventory r A (fun _ => 1) t := by
  let g := 21.53 / 10^9 * D
  have h : 0 ≤ g := by unfold g; positivity
  have l (x) (i : x ∈ A) (y) (j : y ∈ A) : dist x y ≤ g/6.454 := by
    have z := b₀ x i y j
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg Spatial.light_pos.le,
      ← dist_eq_norm,SI.light] at z
    refine (show dist x y ≤ 1/299792458 * D by linarith only [z]).trans ?_
    unfold g
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) d₀
  obtain ⟨u,z⟩ := event_release r n m f p a v₀ c (div_nonneg h (by norm_num)) l
  rw [show 6.454*(g/6.454) = g by ring] at u
  exact ⟨u,⟨sub_nonneg.mpr u.2,
    (sub_le_sub_left u.1 _).trans (remainder r v₀ h p.1)⟩,z⟩

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
