/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticEstimate

/-! # First contact with either invariant torus on a common thermal law -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}


/-- All active contacts in each enclosed inventory unit. -/
structure Both (v : Device τ β) (ℓ t : ℝ) (P : Fin 4 → Measure Book) : Prop where
  inner : ∀ j, AllContacts (P (position j)) (firstMark v) (core v.pair.R v.pair.z) ℓ t
  outer : ∀ j, AllContacts (P (position j)) (secondMark v) (core v.pair.S v.pair.w) ℓ t

/-- A geometric criterion for any realization, chosen without using the path laws. -/
structure Sized (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (α : Fin 6 → ℝ) (w Λ t : ℝ) : Prop where
  inner : ∃ k : Collar (supportField v ε), ∃ M₁ : ℝ,
    Ready k v ε W (firstMark v) M₁ w Λ b ∧
      ∀ j, estimate b k j (core v.pair.R v.pair.z) M₁ α Λ ≤ t
  outer : ∃ k : Collar (supportField v ε), ∃ M₂ : ℝ,
    Ready k v ε W (secondMark v) M₂ w Λ b ∧
      ∀ j, estimate b k j (core v.pair.S v.pair.w) M₂ α Λ ≤ t

theorem Sized.both (s : Sized b W α w Λ t) (h : Measured r y K C)
    (obs : ObservationDomain v W w Λ A D) (p : ∀ i, 0 ≤ α i)
    {Q : Fin 4 → Measure Book} (g : ∀ i, Gross.Tree.Kinetic.Process D r.system i (Q i)) :
    Both v (SI.light*Λ) t Q := by
  obtain ⟨k,M₁,i,zi⟩ := s.inner
  obtain ⟨m,M₂,o,zo⟩ := s.outer
  obtain ⟨px,xy,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  have mo : IsOpen (core v.pair.S v.pair.w) :=
    v.pair.two.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have mi : IsOpen (core v.pair.R v.pair.z) :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  exact ⟨fun j => (i.bound (j:=j) h obs (g _) (p _) mi.measurableSet px
    (fun _ a => h.preserved.clear.inner (subset_closure (v.pair.nest (subset_closure a))))).mono
      (zi j),
    fun j => (o.bound (j:=j) h obs (g _) (p _) mo.measurableSet (px.trans xy)
      (fun _ a => h.preserved.clear.inner (subset_closure a))).mono (zo j)⟩

theorem sizing (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v),
      ∀ {c : ℝ} {x : Zone v.a c 1} {ε : ℝ} {u : Traces v} {J : Gaps u} {M : ℝ},
      ∀ b : Family J x (Spatial.chargeUnit ε) M 10, 0 < ε →
      ∀ α w, ∀ t > (0:ℝ), ∀ᶠ Λ in atTop, Sized b W α w Λ t := by
  obtain ⟨δ,q,k⟩ := surfaces v
  refine ⟨δ,q,?_⟩
  intro W s c x ε u J M b a α w t p
  obtain ⟨k,m,M₁,M₂,i,o⟩ := k W s ε a
  filter_upwards [i.ready w b,o.ready w b,
    estimate_small b k (core v.pair.R v.pair.z) M₁ α p,
    estimate_small b m (core v.pair.S v.pair.w) M₂ α p] with Λ f g r z
  exact ⟨⟨k,M₁,f,r⟩,⟨m,M₂,g,z⟩⟩

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
