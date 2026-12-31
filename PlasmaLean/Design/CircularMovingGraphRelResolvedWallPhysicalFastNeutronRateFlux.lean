/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronBudget

/-! # Two directional neutron fluxes and uniform error at every detector -/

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

variable {C : ℝ}

/-- The square root of the receiver volume times the momentum L² norm
is the only detector dependence. The time, region and response may vary
with the scattering rates. No boundary condition is imposed here. -/
theorem flux (r : Physical d L hi α K)
    (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (k : Charged.Tracking Z V C η) (c : 0 ≤ C) (e : η ∈ Ioc (0:ℝ) 1)
    (p : t ∈ Icc (0:ℝ) 10)
    (a : MeasurableSet A) (l : volume A ≠ ⊤) (j : Measurable q) (h : MemLp q 2 volume) :
    actual r A q true t - actual r A q false t = emitted r A q t - inventory r A q t ∧
    ∀ o, |actual r A q o t - tally A q o t V| ≤
      Real.sqrt (volume.real A * ∫ v, q v ^2) * (10.5*C*η) := by
  let R := (screen_mem a l j h).toLp _
  have f : ⇑R =ᵐ[volume] screen A q := (screen_mem a l j h).coeFn_toLp
  refine ⟨physical_balance r a f n m p src (k.prefix c e p).1,?_⟩
  intro o
  rw [← count_actual r a f o p src,← count_eq_tally a f,← screen_norm a f,Real.sqrt_sq (norm_nonneg _)]
  exact count_error (gate_cont a R o t) (gate_norm a f o t) k c e p

def exit (r : Physical d L hi α K) (A : Set Space) (q : Space → ℝ) (t : ℝ) :=
  ∫ s in Ioc (0:ℝ) t, ∫ z : Space, ∫ p : Space,
    rawLaw v.a.p b.P (r.cells s z) (5,p) *
      (if z ∈ A ∧ (∃ u ∈ Icc s t, z + (u-s) • speed p ∉ A) then q p else 0)

theorem exit_eq (r : Physical d L hi α K) (a : Convex ℝ A) (q : Space → ℝ) (t : ℝ) :
    exit r A q t = actual r A q true t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with p
  simp only [first_exit a h.2,shift]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
