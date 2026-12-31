/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalPresent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumClocks

/-! # Uniform electric clocks and exponential contact at one installation -/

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

open Onset.Exposure

/-- The exponent and gap can be chosen after the particle laws. -/
def Tails {r : Measurement d} {V : ℝ} (g : Extension r V) :=
  ∀ j > (0 : ℝ), ∀ s ≥ (1 : ℝ), 240 * WallBirth.bound b.P ≤ s → Guard ε V L j s α →
    ∀ U : Set Space, (∀ x ∈ U, ∀ z ∈ launchSet v w Λ, j ≤ dist x z) →
      impact g.Q U (count x J ε w Λ S) ≤ 18 * Real.exp (-s / 2) ∧
      (IsClosed U → WallArrival.specific g.Q U (count x J ε w Λ S) ≤
        Fusion.keV * L * (18 * Real.exp (-s / 2)))

theorem Extension.tails {r : Measurement d} {V : ℝ} (g : Extension r V) (k : 0 ≤ V) :
    Tails g := by
  intro j p s u f h U z
  have q (i : Fin 4) : Process (domain b.R Λ) g.data.system i (g.Q i) :=
    (g.laws i).choose_spec.toProcess
  exact ⟨g.data.exp_visits d.room.le (regular _ _) q k u f h p z,
    fun o => g.data.exp_joules d.room.le (regular _ _) q k u f h p o z⟩

/-- One launch, then all six coefficients and every admissible detector
window. The two detector laws apply to every measured continuation,
in particular to the specific full pulse supporting the paths. -/
def Channels (a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ δ)
    (V : ℝ) : Prop :=
  Spectrum.Law a.d₀ ∧ Spectrum.Timing.Clocks a.d₀ ∧ 0 < count x J ε w Λ S ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3),
        d.profile = a.d₀.profile ∧ ∃ r : Measurement d,
          Recorded r y K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
          Onset.CommonResponse a.d₀ a.m a.c₁ a.c₂ r ∧ ∃ g : Extension r V, Tails g

theorem channels {V : ℝ} (k : 0 ≤ V) (u : ExtendsAt b Λ L V hi)
    (a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X ζ l joules frac Lₘ Hₘ δ) :
    Channels a V := by
  have h := Spectrum.law (β₀ := fun _ => 0) a.r₀ (fun _ => le_rfl) a.polarized
  refine ⟨h, Spectrum.Timing.clocks h, count_pos a.r₀, ?_⟩
  intro α n
  obtain ⟨d, e, r, l, f, _⟩ := a.all α n
  obtain ⟨v⟩ := u n r
  exact ⟨d, e, r, l, f, v, v.tails k⟩

def ChannelFamily (b : Family J x (Spatial.chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A + 7000 ≤ F)
    (K C₁ C ρ H Lₘ Hₘ δ : ℝ) : Prop :=
  ∃ V ≥ (0 : ℝ), ∀ᶠ w in atTop, ∃ E₀ B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0 : ℝ), ∀ l > (0 : ℝ), ∀ joules > (0 : ℝ), ∀ frac > (0 : ℝ),
    ∀ᶠ Λ in atTop, ∃ a : Station b y W S w Λ L hi K C₁ C E₀ B Z R ρ H X
      ζ l joules frac Lₘ Hₘ δ, Channels a V

theorem channel_family (q : b.Q < L)
    (f : StationFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ) :
    ChannelFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ := by
  obtain ⟨V,p,j⟩ := extends_all b q hi
  refine ⟨V,p,?_⟩
  unfold StationFamily at f
  filter_upwards [f] with w g
  obtain ⟨E,B,Z,R,X,h⟩ := g
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules u frac v
  filter_upwards [h ζ z l t joules u frac v,j] with Λ a k
  obtain ⟨a⟩ := a
  exact ⟨a, channels p k a⟩

open PhotonCost Withdrawal Distributed

/-- Existence of a common installation with rate-independent observation
bounds, all six detector clocks and exponential control of thermal visits. -/
theorem realized_channels (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    Onset.Sensor.SharpSpan v ∧
    ∃ ρ > (0:ℝ), ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ ∀ ε > (0:ℝ),
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10, Covers b y ∧ ∃ δ > (0:ℝ),
      ∃ Lₘ > (0:ℝ), ∃ Hₘ > (0:ℝ), ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      ChannelFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ := by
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
  exact ⟨K,C₁,C,k',k₁,k₂,channel_family (a.trans_le r) k₃⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
