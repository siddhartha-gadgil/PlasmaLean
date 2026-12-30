/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankMark
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongPaired
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipPaired

/-! # Simultaneous one-way return laws at both magnetic tori -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

def DirectedAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (w Λ B C₀ δ : ℝ) : Prop :=
  ∀ {L F K C : ℝ} {D₀ D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Kinetic.Book},
    Measured r y K C → ObservationDomain v W w Λ D₀ D →
    (∀ i, Kinetic.Dynamics D r.system i (Q i)) → (∀ i, 0 ≤ α i) →
    BothDirected x v Q α (SI.light*Λ) B C₀ δ

theorem paired_directed (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening ρ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∃ B > (1:ℝ), ∃ C > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1,
      ∀ w : ℝ, ∀ᶠ Λ in atTop, DirectedAt b W w Λ B C δ := by
  obtain ⟨ρ,p,h⟩ := paired_cost_signed v
  obtain ⟨ρ',p',h'⟩ := Magnetic.surfaces v
  refine ⟨min ρ ρ',lt_min p p',?_⟩
  intro W s ε e c M x u J b
  obtain ⟨H,pH,δ₀,q,l⟩ := h W (s.trans (thickening_mono (min_le_left _ _) _)) ε e b
  obtain ⟨k,m,M₁,M₂,f,g⟩ := h' W (s.trans (thickening_mono (min_le_right _ _) _)) ε e
  have i := Wait.roof b v.pair.one.emb f
  have j := Wait.roof b v.pair.two.emb g
  obtain ⟨C,s₀,s₁,t⟩ := (i.and (j.and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨B,δ,r⟩ := split_scale pH t q.1
  have a : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! u
    simp [u] at k
  refine ⟨B,r.step,C,t,δ,r.small,?_⟩
  intro w
  filter_upwards [s₀ w,s₁ w,l w] with Λ r₀ r₁ h₀
  intro L F K C' D₀ D S y hi α d r' Q meas obs laws rates
  obtain ⟨one,two⟩ := device r' meas.preserved obs laws
  exact ⟨one.dir_survey v.pair.one.emb (a.subset v.pair.strict.subset).isCompact_closure n
      meas.preserved.clear.first meas obs laws rates r₀ r t h₀.inner,
    two.dir_survey v.pair.two.emb a.isCompact_closure (n.mono v.pair.strict.subset)
      meas.preserved.clear.second meas obs laws rates r₁ r t h₀.outer⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
