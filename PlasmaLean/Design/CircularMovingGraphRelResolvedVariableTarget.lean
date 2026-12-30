/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableUniform

/-! # Moving-field contact target for any measured pulse -/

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

theorem rate_limit (X Y m : ℝ) :
    Tendsto (fun Λ : ℝ => (X/(SI.light*Λ)^2 + Y/(SI.light*Λ)) / m) atTop (𝓝 0) := by
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have h : Tendsto (fun Λ : ℝ => X/(SI.light*Λ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp l)
  have g : Tendsto (fun Λ : ℝ => Y/(SI.light*Λ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop l
  simpa only [zero_add,zero_div] using (h.add g).div_const m

theorem moving_target (g : Radials b y L hi) (pe : 0 < ε) (K : ℝ)
    (s : Smooth k) (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H₀*u)
    (p : 0 ≤ L) (me : MeasurableSet T) (vol : 0 < volume.real T)
    (ha : ∀ i, 0 ≤ α i) (j : PulseSpecies) (pw : 0 < w) (goal : 0 < frac) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Measure Book} {C : ℝ},
      Measured r y K C → ObservationDomain v W w Λ A D →
      Gross.Tree.Kinetic.Process D r.system (position j) R →
      expand Λ T ⊆ shieldInner v W w Λ →
      AllContacts R U T (SI.light*Λ) frac := by
  obtain ⟨_,_,a⟩ := performance g pe K
  obtain ⟨η,ζ,Θ,_,bulk⟩ := a w pw
  obtain ⟨_,_,sing⟩ := SheetRun.cube_rates ha rfl L
  obtain ⟨X,Y,h⟩ := moving_uniform (y:=y) (hi:=hi) (j:=j) (α:=α) b K η ζ
    s c u price p me vol (ha _)
  filter_upwards [bulk,h,(rate_limit X Y (Gross.initial T j)).eventually (gt_mem_nhds goal)]
    with Λ t z d₀ W S A D d r R C m obs law sh
  have j₀ := z m (t sing m.fields).bulk obs law sh
  exact j₀.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal d₀.le) bot_le)

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
