/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceCalibration
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceResolved
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageDevice

/-! # Polarization and repeated passages on a common launch -/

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


variable {Lₘ Hₘ : ℝ}

/-- All contact counts, including repeated passages, use one survey. -/
structure Recorded (r : Measurement d) (y : Zone v.a c 0.9)
    (K C₁ C E B Z R ρ H : ℝ) (X : InterfacePrice) (ζ l joules frac Lₘ Hₘ : ℝ) : Prop
    extends Observations r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ where
  counts : ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
    Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
    Interface.Summary v Q (SI.light*Λ) frac ∧
    X.Check v Q (SI.light*Λ) α ∧ Passage.Sharp r Q Lₘ Hₘ ∧
    Passage.Rice.Marked r Q

theorem Observations.record
    (a : Observations r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ) :
    Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ :=
  ⟨a,a.passage_counts⟩

/-- One profile, one set of angularly uniform coefficients, and one
duration law for all polarizations. The time bounds are common to all
measurements of this launch, including those selected for the surveys. -/
def PolarizedFamily (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (K C₁ C ρ H Lₘ Hₘ : ℝ) : Prop :=
  ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop,
    ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
    ∃ d₀ : BalancedPulse b W S w Λ L F hi (fun _ t => (0:ℝ)/t^3),
      d₀.profile = a ∧ ∃ r₀ : Measurement d₀,
      Recorded r₀ y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
    ∃ m : ℝ → ℝ, (∀ δ > (0:ℝ), 0 < m δ) ∧ ∃ c₁ > (0:ℝ), ∃ c₂ > (0:ℝ),
    Onset.Sensor.Polarized d₀ m c₂ ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a ∧ ∃ r : Measurement d,
        Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
        Onset.CommonResponse d₀ m c₁ c₂ r ∧
        Onset.Validity d₀ (Onset.ceiling (C*(w+14)*Λ^2)) (Onset.areaCeiling b w Λ L C₁)
          c₁ (fun δ _ => m δ) r

theorem SharpFamily.polarize (h : SharpFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ)
    (s : Onset.Sensor.SharpSpan v) :
    PolarizedFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  obtain ⟨T,o⟩ := outer_rolling v
  unfold SharpFamily at h
  unfold PolarizedFamily
  filter_upwards [h] with w g
  obtain ⟨E,B,Z,R,X,f⟩ := g
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules j frac u
  filter_upwards [f ζ z l t joules j frac u,eventually_gt_atTop (w/T)] with Λ a k
  obtain ⟨profile,d₀,e,r₀,h₀,m,m₀,c₁,p₁,c₂,p₂,lo,up,_,v⟩ := a
  have thin : w/Λ < T := by
    apply (div_lt_iff₀ d₀.length).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ o.positive).mp k
  have zero : ∀ _i : Fin 6, (0:ℝ) ≤ 0 := fun _ => le_rfl
  obtain ⟨n,j,h⟩ := s.calibrate (α:=fun _ => 0) (c₁:=c₁) o thin r₀ zero m₀ p₂
    (fun ξ p => by
      obtain ⟨d,_,r,_,u,_⟩ := v ξ p
      exact ⟨d,r,u⟩)
  refine ⟨profile,d₀,e,r₀,h₀.record,n,h.positive,c₁,p₁,c₂,p₂,h,?_⟩
  intro α pos
  obtain ⟨d,h',r,k,i,_⟩ := v α pos
  have b := Onset.Sensor.lower_response i j
  exact ⟨d,h',r,k.record,b,Onset.validity_area k.measured k.performance pos b p₁ h.table⟩

theorem PolarizedFamily.sharp (h : PolarizedFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ) :
    SharpFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  unfold PolarizedFamily at h
  unfold SharpFamily
  filter_upwards [h] with w g
  obtain ⟨E,B,Z,R,X,f⟩ := g
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules j frac u
  filter_upwards [f ζ z l t joules j frac u] with Λ a
  obtain ⟨profile,d₀,e,r₀,h₀,m,m₀,c₁,p₁,c₂,p₂,a,v⟩ := a
  refine ⟨profile,d₀,e,r₀,h₀.toObservations,m,m₀,c₁,p₁,c₂,p₂,_,_,a.table,?_⟩
  intro α pos
  obtain ⟨d,h,r,k,i,y⟩ := v α pos
  exact ⟨d,h,r,k.toObservations,i,y⟩

end Removal


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
