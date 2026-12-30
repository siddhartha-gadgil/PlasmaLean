/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentCombined
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankMark

/-! # Simultaneous return exponents at the two marked tori -/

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


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

/-- Power laws on the same histories for both orientations and both
sampling conventions. The transition at p=1/2 is given by Moment.order. -/
def PowerLaws (P : Measure Kinetic.Book) (A : Set Space) (a B C δ : ℝ) : Prop :=
  ∀ p > (0:ℝ), 0 < Moment.lower B C δ p ∧ 0 < Moment.upper B C δ p ∧
    (1 ≤ a*δ → ∀ w ∈ Icc (0:ℝ) 1,
      (∀ σ, |σ| = 1 → 0 < dirTraffic P A σ - w*dirLag P A σ 10 ∧
        dirMoment P A σ w p ∈ Moment.band B C δ p a) ∧
      0 < traffic P A - w*lag P A 10 ∧
      pooledMoment P A w p ∈ Moment.band B C δ p a)

theorem Directed.power_laws (h : Directed P A U i ℓ a B C δ Z₀) :
    PowerLaws P A a B C δ := by
  intro p u
  exact ⟨(h.prices u).1,(h.prices u).2,
    fun k _ v => ⟨fun _ s => h.moments s k v u,h.pooled k v u⟩⟩

theorem BothDirected.moments {Q : Fin 4 → Measure Kinetic.Book}
    (h : BothDirected x v Q α ℓ B C δ) (i : Fin 4) :
    PowerLaws (Q i) (Gross.region (PhaseData.core v.pair.R v.pair.z) ℓ)
      (α i.castSucc.castSucc) B C δ ∧
    PowerLaws (Q i) (Gross.region (PhaseData.core v.pair.S v.pair.w) ℓ)
      (α i.castSucc.castSucc) B C δ :=
  ⟨(h.inner i).power_laws,(h.outer i).power_laws⟩

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
