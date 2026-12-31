/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalJoint

/-! # Physical installations for the simultaneous observation theorem -/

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

open Removal
variable {K C₁ C E₀ B Z R ρ H ζ l joules frac Lₘ Hₘ δ R₀ : ℝ} {X : InterfacePrice}
variable {a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ δ}
variable {j t η γ ξ θ A B₀ : ℝ}

/-- One radius for the global SI observations, chosen before width,
length, any measurement, thermal scattering rates and the target. -/
def Available (b : Family J x (Spatial.chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A + 7000 ≤ F)
    (K C₁ C ρ H Lₘ Hₘ δ : ℝ) : Prop :=
  ∃ R₀ > (0:ℝ), ∀ᶠ w in atTop, ∃ E₀ B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop, ∃ a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X
      ζ l joules frac Lₘ Hₘ δ, Installed a R₀

theorem available (q : b.Q < L)
    (f : StationFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ) :
    Available b y W S L hi K C₁ C ρ H Lₘ Hₘ δ := by
  obtain ⟨R₀,p,j⟩ := observe b q hi
  refine ⟨R₀,p,?_⟩
  unfold StationFamily at f
  filter_upwards [f] with w g
  obtain ⟨E,B,Z,R,X,h⟩ := g
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules u frac v
  filter_upwards [h ζ z l t joules u frac v,j] with Λ a k
  obtain ⟨a⟩ := a
  exact ⟨a,install a k⟩

open PhotonCost Withdrawal Distributed

/-- For every current tolerance and wall bound the ten-second
construction supplies installations to which `Installed.joint` applies. -/
theorem realized (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    Onset.Sensor.SharpSpan v ∧
    ∃ ρ > (0:ℝ), ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ ∀ ε > (0:ℝ),
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10, Covers b y ∧ ∃ δ > (0:ℝ),
      ∃ Lₘ > (0:ℝ), ∃ Hₘ > (0:ℝ), ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      Available b y W S L hi K C₁ C ρ H Lₘ Hₘ δ := by
  obtain ⟨v,j,h,ρ,p,W,u,J,M,S,m,zones⟩ := Removal.realized_station pt pb
  refine ⟨v,j,h,ρ,p,W,u,J,M,S,m,?_⟩
  intro c t
  obtain ⟨x,y,q,k,f⟩ := zones c t
  refine ⟨x,y,q,k,?_⟩
  intro ε e
  obtain ⟨b,bc,δ,pδ,Lₘ,l,Hₘ,g,H,g',L₀,a,z⟩ := f ε e
  refine ⟨b,bc,δ,pδ,Lₘ,l,Hₘ,g,H,g',L₀,a,?_⟩
  intro L r F r' hi
  obtain ⟨K,C₁,C,k',k₁,k₂,k₃⟩ := z L r F r' hi
  exact ⟨K,C₁,C,k',k₁,k₂,available (a.trans_le r) k₃⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
