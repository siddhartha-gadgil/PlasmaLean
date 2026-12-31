/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronNestedKinetic

/-! # Time before the first appreciable energy release at a separated receiver -/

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

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

/-- A lower flight time at a separated receiver. Charged particles
may react in the intervening region. Their effect is bounded by the
arbitrarily small error in the high-scattering regime. -/
theorem separated_delay (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 5 = 0 →
    (∀ i, i ≠ 5 → H ≤ α i) → ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Icc (0:ℝ) 10, ∀ A U : Set Space, MeasurableSet A → volume A ≠ ⊤ →
    Convex ℝ A → MeasurableSet U → scaledOuter v.v Λ ⊆ U → expand Λ W ⊆ U →
    ∀ δ ≥ (0:ℝ), separated U A δ →
      let N := exit r A (fun _ => 1) t
      let E := exit r A (Kernel.kineticTest Collision.N) t
      N ≤ Stability.burn v.a.p b.P r.cells univ (max 0 (t-δ)) + η*t ∧
      E ∈ Icc (11489*N) (16290*N) ∧
      (t ≤ δ → N ≤ η*t ∧ E ≤ 16290*η*t) := by
  obtain ⟨g⟩ := radials b cover h.room f hi
  obtain ⟨H,j,l⟩ := c₀.rates h g mw e
  refine ⟨H,j,?_⟩
  intro α n _ k K r t u A U a v₀ c q w z δ b₀ m
  have i := early_residual (l α n k r) n f u a v₀ c q w z m b₀
  have x := kinetic_ratio r n f u a v₀ true
  rw [← exit_eq r c,← exit_eq r c] at x
  refine ⟨i,x,fun y => ?_⟩
  rw [max_eq_left (sub_nonpos.mpr y),Stability.burn,intervalIntegral.integral_same,zero_add] at i
  exact ⟨i,by linarith only [i,x.2]⟩

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
