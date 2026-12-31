/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalImpact

/-! # One physical law for all target sets -/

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
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

variable {r : Measurement d} {s : SI.System univ} {δ γ θ R : ℝ}

/-- All four path laws are chosen before the target, separation or rate
floor. Their occupation and contact estimates refer to the same free
Maxwell evolution. -/
structure Observed (r : Measurement d) (R : ℝ) (s : SI.System univ)
    (Q : Fin 4 → Measure Book) : Prop where
  free : Global r s
  chamber : ∀ i, (s.u i).R = R
  brownian : ∀ i, ∃ B, WeakSDE (domain b.R Λ) s i (Q i) B
  bound : ∀ γ > (0:ℝ), Floor γ α → ∀ δ > (0:ℝ), ∀ U : Set Space,
    (∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) →
      impact Q U (count x J ε w Λ S) ≤ tariff b S w Λ L δ / γ

/-- The required rate threshold for a strict per-electron budget θ.
Every larger thermal rate vector works at the same scale and width. -/
def threshold (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ θ : ℝ) := 1 + |tariff b S w Λ L δ| / θ

theorem Observed.small {Q : Fin 4 → Measure Book}
    (e : Observed r R s Q) (pos : 0 < δ) (pt : 0 < θ)
    (fl : Floor (threshold b S w Λ L δ θ) α)
    (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    impact Q U (count x J ε w Λ S) < θ := by
  have hp : 0 < threshold b S w Λ L δ θ := by unfold threshold; positivity
  refine lt_of_le_of_lt (e.bound _ hp fl δ pos U sep) ((div_lt_iff₀ hp).2 ?_)
  rw [threshold, mul_add, mul_one, mul_div_cancel₀ _ pt.ne']
  exact lt_of_le_of_lt (le_abs_self _) (lt_add_of_pos_left _ pt)

def Observations (b : Family J x (Spatial.chargeUnit ε) M 10) (Λ L R : ℝ)
    (hi : Rel.Collision.A + 7000 ≤ F) : Prop :=
  ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
    ∀ {w : ℝ} {W S} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}
      (r : Measurement d), ∃ s Q, Observed r R s Q

theorem observe (b : Family J x (Spatial.chargeUnit ε) M 10)
    (ql : b.Q < L) (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ R > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, Observations b Λ L R hi := by
  obtain ⟨R,p,h⟩ := simultaneous b ql hi
  refine ⟨R,p,?_⟩
  filter_upwards [h] with Λ h
  intro α n w W S d r
  obtain ⟨s,g,k,Q,j⟩ := h n r
  refine ⟨s,Q,g,k,j,?_⟩
  intro γ pg f δ pd U sep
  have q (i : Fin 4) : Process (domain b.R Λ) s i (Q i) :=
    (j i).choose_spec.toProcess
  exact g.impact_le (regular _ _) q n pg f pd sep

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
