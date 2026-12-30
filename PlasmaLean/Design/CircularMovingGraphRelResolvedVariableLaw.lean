/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableTarget

/-! # Diffusive contact cap for the Brownian law of a measured pulse -/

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

/-- For every sufficiently large balanced pulse with clear marked tori,
one measured representative realizes the requested contact cap. The
denominator is strictly positive for each admissible observation domain.
Agreement of the reference field and launch field is optional. -/
theorem moving_law (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) (p : 0 ≤ L) (ql : b.Q < L) (lf : L ≤ F)
    (hi : Rel.Collision.A+7000 ≤ F)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H₀*u)
    (me : MeasurableSet T) (vol : 0 < volume.real T)
    (j : PulseSpecies) (pw : 0 < w) (goal : 0 < frac) :
    ∃ K C : ℝ, ∀ᶠ Λ : ℝ in atTop, ∀ {W S}
      (d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)), ToriClear v W w Λ →
      ∃ r : Measurement d, Measured r y K C ∧ ∀ {A D}, ObservationDomain v W w Λ A D →
        expand Λ T ⊆ shieldInner v W w Λ →
        ∃ R Z, WeakSDE D r.system (position j) R Z ∧
          0 < R.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) ∧
          AllContacts R U T (SI.light*Λ) frac := by
  obtain ⟨g⟩ := radials b cover ql lf hi
  obtain ⟨K,C,_,_,h⟩ := measured b cover ha ql lf hi
  refine ⟨K,C,?_⟩
  filter_upwards [h w pw,moving_target g pe K s c u price p me vol ha j pw goal]
    with Λ h₀ cap W S d clear
  obtain ⟨r,m⟩ := h₀ d clear
  refine ⟨r,m,?_⟩
  intro A D obs sh
  obtain ⟨R,Z,z⟩ := r.kinetic_sde m.preserved obs (position j) (ha _)
  exact ⟨R,Z,z,resident_positive m.preserved obs z.toProcess me vol sh,
    cap m obs z.toProcess sh⟩

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
