/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakBound

/-! # Neutron energy escape cannot be suppressed by charged-particle scattering -/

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

theorem short_of_size (u : 0 ≤ D) (f : 0 < stock v W Λ)
    (p : volume.real (expand Λ W) ≤ stock v W Λ) (k : D ≤ 3000 * t) :
    short v W Λ (21.53/10^9*D) t := by
  unfold short ceiling
  unfold stock at *
  linarith only [mul_le_mul_of_nonneg_left p u,mul_le_mul_of_nonneg_right k f.le,
    mul_nonneg u f.le]

theorem short_of_collar (u : 0 ≤ D) (f : 0 < stock v W Λ)
    (p : volume.real (expand Λ W) ≤ 0.01 * stock v W Λ) (k : D ≤ 150000 * t) :
    short v W Λ (21.53/10^9*D) t := by
  unfold short ceiling
  unfold stock at *
  linarith only [mul_le_mul_of_nonneg_left p u,mul_le_mul_of_nonneg_right k f.le,
    mul_nonneg u f.le]

/-- The charge thresholds are fixed independently of the receiver and
the time horizon. At zero neutron scattering, over 99 percent of all
D–T events have contributed an internally born neutron that already
passed out of the receiver. Their energy alone exceeds 77 percent of
the total fusion mass release throughout space. The physical size test
uses metres and the observation time uses seconds. -/
theorem escape (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (f : L ≤ F) (bw : Bornology.IsBounded W)
    (mw : MeasurableSet W) (p : 0 < stock v W Λ) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 5 = 0 →
    (∀ i, i ≠ 5 → H ≤ α i) → ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Ioc (0:ℝ) 10, ∀ A : Set Space, MeasurableSet A → volume A ≠ ⊤ →
    Convex ℝ A → scaledOuter v.v Λ ⊆ A → expand Λ W ⊆ A →
    ∀ D ≥ (0:ℝ), (∀ x ∈ A, ∀ y ∈ A, dist (SI.light • x) (SI.light • y) ≤ D) →
    short v W Λ (21.53/10^9 * D) t → leak r A t := by
  obtain ⟨g⟩ := radials b cover h.room f hi
  obtain ⟨H,j,l⟩ := c₀.rates h g mw (show 0 < 0.000001 * stock v W Λ by positivity)
  refine ⟨H,j,?_⟩
  intro α n z k K r t u A a v₀ c q w D d₀ b₀ m
  exact leak_of_readings (l α n k r) mw (expand_bounded d.length bw).measure_lt_top.ne
    n z f a v₀ c q w p u d₀ b₀ m

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
