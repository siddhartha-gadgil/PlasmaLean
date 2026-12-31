/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthCollars

/-! # The exact preparation threshold also gives a funded pulse -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

def Supported (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (S : ℝ → Ray.MatrixField) (w Λ : ℝ) :=
  ∃ d : Loaded b W S w Λ, ∃ L₀ > b.Q + 2,
    ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F, Shift.SharpPulse d L hi

/-- Fixed choices for all sufficiently small relative radii. The equivalence
is specific to the chosen preparation and the given admissibility conditions. -/
structure Range (b : Family J x (Spatial.chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (δ : ℝ) : Prop where
  data : Prepared b y W S δ
  pulse : ∀ r ∈ Ioc (0 : ℝ) δ, ∀ w > (0 : ℝ),
    threshold J x (Spatial.chargeUnit ε) r (S r) ≤ w ↔ Supported b W S w (w / r)

theorem Range.endpoint (g : Range b y W S δ) (hr : r ∈ Ioc (0 : ℝ) δ) :
    let a := threshold J x (Spatial.chargeUnit ε) r (S r)
    a ∈ Ioc (0 : ℝ) (b.w₀ / 2) ∧ Supported b W S a (a / r) ∧
    ∀ w ∈ Ioo (0 : ℝ) a,
      ∃ p, Matched.launch x (Spatial.chargeUnit ε) (J.state w (w / r) (S r)) p < 0 := by
  have f := g.data.2.2.1
  have h := f.price r hr
  exact ⟨h,(g.pulse r hr _ h.1).mp le_rfl,fun _ p => f.negative hr p.1 p.2⟩

theorem funded (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9) :
    ∃ ρ > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ρ, ∃ M S, ∀ ε > (0 : ℝ),
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10, ∃ δ,
      Range b y (thickening s (faces v)) S δ := by
  obtain ⟨ρ,p,h⟩ := Shift.reference_visits v
  obtain ⟨R,q,j⟩ := collars J x y
  refine ⟨min ρ R,lt_min p q,?_⟩
  intro s e
  obtain ⟨i,t⟩ := le_min_iff.mp e.2
  have k := (LaunchStress.faces_compact v).isBounded.thickening (δ := s)
  obtain ⟨M,S,g⟩ := j s ⟨e.1,t⟩
  refine ⟨M,S,?_⟩
  intro ε f
  obtain ⟨b,δ,c⟩ := g ε f
  refine ⟨b,δ,c,?_⟩
  intro r hr w pw
  constructor
  · intro a
    obtain ⟨d,ga,he⟩ := (c.equiv isOpen_thickening.measurableSet hr pw).mp a
    obtain ⟨L₀,l,z⟩ := h b c.2.1 pw
    exact ⟨d,L₀,l,fun L u F v hi => z L u F v hi d (thickening_mono i _) k
      isOpen_thickening.measurableSet ga he⟩
  exact fun ⟨d,_⟩ => (c.2.2.1.iff hr pw).mp ⟨d⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
