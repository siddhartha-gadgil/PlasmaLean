/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticLimit

/-! # Choosing a common winding clearance before the physical normalization -/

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


theorem restricted_mark {u : InteriorSeed v.poly} {R Z : ℝ → ℝ → ℝ}
    (p : 0 < ε) (e : u.RealizedTorus (v.v.field v.H) R Z)
    (s : range (Forms.torusMap R Z) ⊆ LaunchStress.quiet v ρ) :
    ∃ k : Collar (supportField v ε), Smooth k ∧ Geometry k v ε (range (Forms.torusMap R Z)) ∧
      closure k.Ω ⊆ LaunchStress.quiet v ρ := by
  have t := field_rescale (S:=R) (w:=Z) (x:=u.ι) (B:=v.v.field v.H) (L:=1)
    (by simpa using e.field) one_pos (magnetic_positive p)
  have c : ContDiffOn ℝ ∞ (supportField v ε) (LaunchStress.quiet v ρ) :=
    contDiffOn_const.smul (fun x i => ((vacuum_analytic v.vac) x i.1).contDiffAt.contDiffWithinAt)
  obtain ⟨k,t,r⟩ := smooth_collar e.emb e.analytic e.irr t (LaunchStress.quiet_open v ρ) c s
  exact ⟨k,t,⟨fun _ _ => rfl,r.compact,fun _ i => (r.inside i).1,r.cover,r.strips⟩,r.inside⟩

structure Surface (k : Collar B) (v : Device τ β) (ε : ℝ) (W U : Set Space)
    (M₀ : ℝ) : Prop where
  smooth : Smooth k
  geom : Geometry k v ε U
  price : 0 < M₀
  thin : ∀ s ∈ Icc (0:ℝ) (1/2), volume.real (k.strip s) ≤ M₀ * s
  safe : ∀ w : ℝ, ∀ᶠ Λ in atTop, expand Λ k.Ω ⊆ shieldInner v W w Λ

theorem surfaces (v : Device τ β) :
    ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), ∀ ε > (0:ℝ),
      ∃ k m : Collar (supportField v ε), ∃ M₁ M₂ : ℝ,
        Surface k v ε W (firstMark v) M₁ ∧ Surface m v ε W (secondMark v) M₂ := by
  have b : IsCompact (firstMark v ∪ secondMark v) :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.union
      v.pair.two.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨e,p,j⟩ := LaunchStress.quiet_contains v b (union_subset v.pair.first v.pair.second)
  refine ⟨e/2,half_pos p,?_⟩
  intro W s ε q
  obtain ⟨t,u⟩ := union_subset_iff.mp (j e ⟨p,le_rfl⟩)
  obtain ⟨k,g,a,c⟩ := restricted_mark q v.pair.one t
  obtain ⟨m,h,d,f⟩ := restricted_mark q v.pair.two u
  obtain ⟨M₁,z₁,i₁⟩ := a.linear
  obtain ⟨M₂,z₂,i₂⟩ := d.linear
  refine ⟨k,m,M₁,M₂,⟨g,a,z₁,i₁,?_⟩,⟨h,d,z₂,i₂,?_⟩⟩
  · exact fun w => (shield_contains p s w).mono fun _ t =>
      (preimage_mono (subset_closure.trans c)).trans t.2
  exact fun w => (shield_contains p s w).mono fun _ t =>
    (preimage_mono (subset_closure.trans f)).trans t.2

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
