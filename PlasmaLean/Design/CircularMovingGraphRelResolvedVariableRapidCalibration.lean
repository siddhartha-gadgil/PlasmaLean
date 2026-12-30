/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRapidField

/-! # High-rate normalized fraction with separate field error -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Rapid
open Interface
variable {O : Set Space} {t X₀ X₁ : ℝ}

theorem calibrated (g : Radials b y L hi)
    (s : Located k O U H₀) (z : ∀ x ∈ k.Ω, ContDiffAt ℝ 2 k.h x)
    (p : 0 ≤ L) (i : Fin 4) (j : PulseSpecies) (pw : 0 < w) :
    ∃ X₀ X₁ : ℝ, 0 ≤ X₀ ∧ 0 ≤ X₁ ∧ ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R Z : Measure Book} {K C : ℝ},
      (∀ m, 0 ≤ α m) → 1 ≤ α i.castSucc.castSucc →
      Measured r y K C → ObservationDomain v W w Λ A D →
      Gross.Tree.Kinetic.Process D r.system i R → Gross.Tree.Kinetic.Process D r.system (position j) Z →
      R.real (reaching U (SI.light*Λ)) /
          Z.real (Crossing.residents (Gross.region (seedCell v) (SI.light*Λ)) 0) ≤
        combinedPrice X₀ X₁ (α i.castSucc.castSucc) /
          (SI.light * Λ * Gross.initial (seedCell v) j) := by
  obtain ⟨D₀,_,a⟩ := g.joint
  obtain ⟨C₀,bd⟩ := v.cap
  let η := eScale ε ^ 2 * SI.light^3 * (D₀*(w+14)) / SI.light^2
  let ζ := bScale ε ^ 2 * SI.light^3 * (D₀*(w+14)) / SI.light^2
  obtain ⟨a₀,p₀,cert⟩ := moving k z s.compact i p
  obtain ⟨N,Q,birth⟩ := birth_bound b L
  obtain ⟨G,_,q⟩ := reference_bound k s.compact

  let H := 3*a₀*H₀
  refine ⟨areaPrice b L N Q H,exposurePrice b L SI.light η ζ (H*initialPrice ε (‖readB‖ * C₀ + C₀) G) H,?_,?_,?_⟩
  · have x := s.positive
    exact mul_nonneg (by unfold H; positivity)
      (add_nonneg (entryCap_nonneg _ _ _ _) (powerCap_nonneg _ _ _))
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [a w pw,l.eventually (eventually_ge_atTop 1),l.eventually (eventually_ge_atTop (6*a₀)),
    (l.const_mul_atTop k.positive).eventually (eventually_gt_atTop (10*a₀))]
    with Λ f big thin small W S A D α d r R Z K C ha h m obs law init
  obtain ⟨_,_,sg⟩ := SheetRun.cube_rates ha rfl L
  obtain ⟨v₁,v₂⟩ := f d sg _ r.traces
  have e := measured_count m.fields (Measurement.bulk g v₁ v₂) bd s obs law cert (Speed.light i L)
    birth big h rfl p₀ small thin q
  rw [resident_mass m.preserved obs init (cell_meas v) (cell_volume v) (cell_quiet m.preserved.clear)]
  have l₀ := mul_pos light_pos d.length
  have j₀ := Gross.initial_pos (cell_volume v) j
  refine (div_le_div_of_nonneg_right e (mul_pos (pow_pos l₀ 3) j₀).le).trans_eq ?_
  unfold H η ζ
  field_simp

end Rapid
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
