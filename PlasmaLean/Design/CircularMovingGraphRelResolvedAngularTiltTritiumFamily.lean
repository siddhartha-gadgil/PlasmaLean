/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceRealized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumNoUniform

/-! # One launch with simultaneous positive and sharp negative timing statements -/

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

/-- The reference launch and all rate-varying surveys share the same
physical profile. A direction chosen from the reference wall detects
failure of an interval controlled by the two initial dipole rates alone. -/
def TritiumFamily (dir : Space) (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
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
    Onset.Tritium.SharpInterval d₀ dir ∧
    Onset.Tritium.Obstruction d₀ dir ∧
    (¬ Onset.Tritium.UniformDipoleTime d₀) ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a ∧ ∃ r : Measurement d,
        Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
        Onset.CommonResponse d₀ m c₁ c₂ r ∧
        Onset.Validity d₀ (Onset.ceiling (C*(w+14)*Λ^2)) (Onset.areaCeiling b w Λ L C₁)
          c₁ (fun δ _ => m δ) r

theorem PolarizedFamily.tritium (h : PolarizedFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ)
    {dir : Space} (g : Onset.Tritium.EdgeDirection v dir) :
    TritiumFamily dir b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  unfold PolarizedFamily at h
  unfold TritiumFamily
  filter_upwards [h] with w g₀
  obtain ⟨E,B,Z,R,X,f⟩ := g₀
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules j frac u
  filter_upwards [f ζ z l t joules j frac u] with Λ a
  obtain ⟨profile,d₀,e,r₀,h₀,m,m₀,c₁,p₁,c₂,p₂,b₀,v⟩ := a
  have k : Onset.Tritium.AllRates d₀ := by
    intro α pos
    obtain ⟨w,_,r,_⟩ := v α pos
    exact ⟨w,⟨r⟩⟩
  have x := g.sharp b₀ k
  exact ⟨profile,d₀,e,r₀,h₀,m,m₀,c₁,p₁,c₂,p₂,b₀,x,x.obstruction,x.obstruction.failure g.unit,v⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
