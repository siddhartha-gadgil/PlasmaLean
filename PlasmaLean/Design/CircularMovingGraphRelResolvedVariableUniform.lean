/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableScaled
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticFraction

/-! # Uniform contact control across a family of finite moving-field devices -/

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

theorem of_ratio {f : ℝ} (h : 0 < R.real (Crossing.residents (Gross.region T ℓ) 0))
    (g : IsFiniteMeasure R)
    (z : R.real (reaching U ℓ) / R.real (Crossing.residents (Gross.region T ℓ) 0) ≤ f) :
    AllContacts R U T ℓ f := by
  rw [measureReal_def] at h
  rw [AllContacts,← ENNReal.ofReal_toReal (measure_ne_top R (reaching U ℓ)),
    ← ENNReal.ofReal_toReal (measure_ne_top R (Crossing.residents (Gross.region T ℓ) 0)),
    ← ENNReal.ofReal_mul' h.le]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ h).mp z)

/-- All constants are chosen before the physical scale, observation
chamber, particular evolution, and path law. The strip may cross a
time-dependent region. Only T is required to remain in the quiet zone. -/
theorem moving_uniform (b : Family J x (Spatial.chargeUnit ε) M 10)
    (K η ζ : ℝ) (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H₀*u)
    (p : 0 ≤ L) (me : MeasurableSet T) (vol : 0 < volume.real T)
    (q : 0 ≤ α (position j).castSucc.castSucc) :
    ∃ X Y : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {W S w A D}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Measure Book} {C Θ : ℝ},
      Measured r y K C → r.Bulk η ζ Θ →
      ObservationDomain v W w Λ A D → Gross.Tree.Kinetic.Process D r.system (position j) R →
      expand Λ T ⊆ shieldInner v W w Λ →
      AllContacts R U T (SI.light*Λ) ((X/(SI.light*Λ)^2 + Y/(SI.light*Λ)) / Gross.initial T j) := by
  obtain ⟨N,Q,birth⟩ := birth_bound b L
  obtain ⟨G,_,a⟩ := reference_bound k c
  let a₀ := max 1 (L / |Collar.coupling (position j)| * k.A)
  have pos : 0 < a₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cov : L / |Collar.coupling (position j)| * k.A ≤ a₀ := le_max_right _ _
  let H := 3*a₀*H₀
  refine ⟨driftPrice k (position j) L SI.light a₀ (b.P.A+10*b.N) H,
    dynamicPrice b k (position j) L SI.light a₀ (α (position j).castSucc.castSucc)
      N Q η ζ (H * initialPrice ε K G) H,?_⟩
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [l.eventually (eventually_ge_atTop (6*a₀)),
    (l.const_mul_atTop k.positive).eventually (eventually_gt_atTop (10*a₀))]
    with Λ thin small W S w A D d r R C Θ h t obs g sh
  exact of_ratio (resident_positive h.preserved obs g me vol sh) g.finite
    (moving_relative h t s c u obs g p light_pos.le (Speed.light _ _) pos cov small thin
      q birth price a me vol sh)

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
