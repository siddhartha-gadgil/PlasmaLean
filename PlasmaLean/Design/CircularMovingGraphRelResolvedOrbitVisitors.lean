/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitPairFit

/-! # Magnetic contact at both tori for one measured history law -/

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

variable {m : Collar B} {j : PulseSpecies} {s M₁ M₂ : ℝ}

/-- Distinct initial visitors from either side are compared with
the initial stock of the selected isotope or electrons in each cell. -/
structure Visitors (k m : Collar B) (v : Device τ β) (j : PulseSpecies)
    (ℓ s M₁ M₂ : ℝ) (R : Measure Book) : Prop where
  inner : Access k (firstMark v) ℓ j s M₁ R
  outer : Access m (secondMark v) ℓ j s M₂ R
  first : Fraction R (firstMark v) (core v.pair.R v.pair.z) ℓ
    (M₁*s / volume.real (core v.pair.R v.pair.z))
  second : Fraction R (secondMark v) (core v.pair.S v.pair.w) ℓ
    (M₂*s / volume.real (core v.pair.S v.pair.w))

theorem PairFit.visitors (f : PairFit k m v W ε w Λ (position j) P s M₁ M₂)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (a : α (position j).castSucc.castSucc = 0) (u : Radius x (position j) P)
    (g : Controlled D r.system (position j) R) :
    Visitors k m v j (SI.light*Λ) s M₁ M₂ R := by
  obtain ⟨px,xy,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  have i := f.first.access h obs g a u
  have o := f.second.access h obs g a u
  have mo : IsOpen (core v.pair.S v.pair.w) :=
    v.pair.two.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have mi : IsOpen (core v.pair.R v.pair.z) :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  exact ⟨i,o,i.relative h obs g.toProcess mi.measurableSet px
      (fun _ t => h.preserved.clear.inner (subset_closure (v.pair.nest (subset_closure t))))
      f.first.price.le f.first.positive.le,
    o.relative h obs g.toProcess mo.measurableSet (px.trans xy)
      (fun _ t => h.preserved.clear.inner (subset_closure t))
      f.second.price.le f.second.positive.le⟩

/-- The stipulated rate need vanish only for this species. -/
theorem PairFit.kinetic (f : PairFit k m v W ε w Λ (position j) P s M₁ M₂)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (a : α (position j).castSucc.castSucc = 0) (u : Radius x (position j) P) :
    ∃ R Z, WeakSDE D r.system (position j) R Z ∧
      Visitors k m v j (SI.light*Λ) s M₁ M₂ R := by
  obtain ⟨R,Z,g⟩ := r.kinetic_sde h.preserved obs (position j) a.ge
  exact ⟨R,Z,g,f.visitors h obs a u g.toControlled⟩

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
