/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRelative

/-! # Measure every species against a positive initial resident population -/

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

namespace Interface
variable {O : Set Space}

abbrev seedCell (v : Device τ β) := core v.pair.S v.pair.w

theorem cell_volume (v : Device τ β) : 0 < volume.real (seedCell v) := by
  obtain ⟨p,a,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  exact p.trans a

theorem cell_meas (v : Device τ β) : MeasurableSet (seedCell v) :=
  (v.pair.two.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    _).measurableSet

theorem cell_quiet (t : ToriClear v W w Λ) : expand Λ (seedCell v) ⊆ shieldInner v W w Λ :=
  fun _ i => t.inner (subset_closure i)

theorem reaching_union (R : Measure Book) [IsFiniteMeasure R] (U H : Set Space) (ℓ : ℝ) :
    R.real (reaching (U ∪ H) ℓ) ≤ R.real (reaching U ℓ) + R.real (reaching H ℓ) := by
  have z : reaching (U ∪ H) ℓ ⊆ reaching U ℓ ∪ reaching H ℓ := by
    rintro x ⟨t,m,a|a⟩
    · exact Or.inl ⟨t,m,a⟩
    exact Or.inr ⟨t,m,a⟩
  exact (measureReal_mono z).trans (measureReal_union_le _ _)
theorem target (g : Radials b y L hi) (pe : 0 < ε) (K : ℝ)
    (s : Located k O U H₀)
    (p : 0 ≤ L) (me : MeasurableSet T) (vol : 0 < volume.real T)
    (ha : ∀ i, 0 ≤ α i) (i : Fin 4) (j : PulseSpecies) (pw : 0 < w) (goal : 0 < frac) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R Z : Measure Book} {C : ℝ},
      Measured r y K C → ObservationDomain v W w Λ A D →
      Gross.Tree.Kinetic.Process D r.system i R → Gross.Tree.Kinetic.Process D r.system (position j) Z →
      expand Λ T ⊆ shieldInner v W w Λ →
      R.real (reaching U (SI.light*Λ)) ≤
        frac * Z.real (Crossing.residents (Gross.region T (SI.light*Λ)) 0) := by
  obtain ⟨_,_,a⟩ := performance g pe K
  obtain ⟨η,ζ,Θ,_,bulk⟩ := a w pw
  obtain ⟨_,_,sing⟩ := SheetRun.cube_rates ha rfl L
  obtain ⟨X,Y,h⟩ := uniform (y:=y) (hi:=hi) (i:=i) (j:=j) (α:=α) b K η ζ
    s p me vol (ha _)
  filter_upwards [bulk,h,(rate_limit X Y (Gross.initial T j)).eventually (gt_mem_nhds goal)]
    with Λ t z d₀ W S A D d r R Z C m obs law f sh
  have j₀ := z m (t sing m.fields).bulk obs law f sh
  exact (div_le_iff₀ (resident_positive m.preserved obs f me vol sh)).mp (j₀.trans d₀.le)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
