/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetAll
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceLimits

/-! # Joint performance and sharp-rate launch calibration on one device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}


/-- All geometric, dynamical and calibration constants precede the
rates. The zero-rate reference in this statement realizes the same
measured launch and has all of the same general performance properties. -/
def CalibratedFleet (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (K C₁ C ρ H : ℝ) : Prop :=
  ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop,
    ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
    ∃ d₀ : BalancedPulse b W S w Λ L F hi (fun _ t => (0:ℝ)/t^3),
      d₀.profile = a ∧ ∃ r₀ : Measurement d₀, Fleet r₀ y K C₁ C E B Z R ρ H X ζ l joules frac ∧
    ∃ m : ℝ → ℝ, (∀ δ > (0:ℝ), 0 < m δ) ∧ ∃ c₁ > (0:ℝ), ∃ c₂ > (0:ℝ),
    ∃ lo up, Onset.Sensor.DirectionTable d₀ lo up ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a ∧ ∃ r : Measurement d, Fleet r y K C₁ C E B Z R ρ H X ζ l joules frac ∧
        Onset.CommonResponse d₀ m c₁ c₂ r ∧
        Onset.Validity d₀ (Onset.ceiling (C*(w+14)*Λ^2)) (Onset.linearPrice b w Λ L) c₁ lo r

theorem Combined.calibrate
    (a : Combined b y W S L hi K C₁ C ρ H (fun α => ∀ i, 0 ≤ α i)) :
    CalibratedFleet b y W S L hi K C₁ C ρ H := by
  unfold Combined at a
  unfold CalibratedFleet
  filter_upwards [a] with w j
  obtain ⟨E,B,Z,R,X,f⟩ := j
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ p l q joules z frac pf
  filter_upwards [f ζ p l q joules z frac pf] with Λ g
  obtain ⟨a,u⟩ := g
  have zero : ∀ _i : Fin 6, (0:ℝ) ≤ 0 := fun _ => le_rfl
  obtain ⟨d₀,h₀,r₀,k₀⟩ := u (fun _ => 0) zero
  obtain ⟨m,k,c₁,p,c₂,q,z⟩ := Onset.common_prices (α:=fun _ => 0) r₀ zero
  obtain ⟨lo,up,v⟩ := Onset.Sensor.table (α:=fun _ => 0) r₀ zero
  refine ⟨a,d₀,h₀,r₀,k₀,m,k,c₁,p,c₂,q,lo,up,v,?_⟩
  intro α n
  obtain ⟨d,h,r,a⟩ := u α n
  have o := z n r
  exact ⟨d,h,r,a,o,Onset.validity a.performance n o p v⟩

theorem ten_second_calibrated (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      CalibratedFleet b y W S L hi K C₁ C ρ H := by
  obtain ⟨ρ,p,δ,q,a⟩ := ten_second_fleet_all v
  refine ⟨ρ,p,δ,q,?_⟩
  intro W s o k
  obtain ⟨u,J,M,S,n,f⟩ := a W s o k
  refine ⟨u,J,M,S,n,?_⟩
  intro c x y ε pe
  obtain ⟨b,z,H,g,L₀,i,r⟩ := f x y pe
  refine ⟨b,z,H,g,L₀,i,?_⟩
  intro L l F t hi
  obtain ⟨K,C₁,C,pK,p₁,pC,m⟩ := r L l F t hi
  exact ⟨K,C₁,C,pK,p₁,pC,m.calibrate⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
