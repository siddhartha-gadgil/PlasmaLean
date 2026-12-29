/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitCut

/-! # Exterior passage through both marked tori and a simultaneous ball survey -/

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

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

open Crossing
variable {P : Measure Gross.Tree.Kinetic.Book} {B : Set Space}

omit h k in
def ExteriorBudget (P : Measure Gross.Tree.Kinetic.Book) (B : Set Space) (frac : ℝ) :=
  P (SurfaceExit.passages B I) ≤ ENNReal.ofReal (frac/2) * P (residents B 0)

theorem torus_budget (e : EmbeddedTorus R Z)
    (l : Bornology.IsBounded (core R Z))
    (q : expand Λ (closure (core R Z)) ⊆ shieldInner v W w Λ)
    (s : r.Crossings (torusMap R Z) (core R Z) frac joules)
    (j : PulseSpecies) (g : Gross.Tree.Kinetic.Dynamics D r.system (position j) P) :
    ExteriorBudget P (Gross.region (core R Z) (SI.light*Λ)) frac := by
  have o : IsOpen (core R Z) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  refine r.scaled_budget h k o l q e.toPeriodicC2Torus.contDiff_torusMap ?_ s j g
  obtain ⟨_,_,a⟩ := Flights.torus_square e.toPeriodicC2Torus
  rw [angularCell,← a]
  exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _

theorem marked_budget (s : r.Survey l frac joules)
    (j : PulseSpecies) (g : Gross.Tree.Kinetic.Dynamics D r.system (position j) P) :
    let C := SI.light*Λ
    ExteriorBudget P (Gross.region (core v.pair.R v.pair.z) C) frac ∧
    ExteriorBudget P (Gross.region (core v.pair.S v.pair.w) C) frac := by
  have b : Bornology.IsBounded (core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  exact ⟨r.torus_budget h k v.pair.one.emb (b.subset v.pair.strict.subset)
      (fun _ i => h.clear.inner (subset_closure (v.pair.nest i))) s.first j g,
    r.torus_budget h k v.pair.two.emb b h.clear.inner s.second j g⟩

/-- One physical trajectory ensemble per species controls both tori and
all the balls. The torus events require reaching the open exterior. The
ball events include boundary contact. Both events count histories at
most once and include particles entering after the initial slice. -/
theorem simultaneous_budget (s : r.Survey l frac joules) (pl : 0 < l) (j : PulseSpecies)
    (p : 0 ≤ α (position j).castSucc.castSucc) :
    ∃ P B, Gross.Tree.Kinetic.WeakSDE D r.system (position j) P B ∧
      let C := SI.light*Λ
      ExteriorBudget P (Gross.region (core v.pair.R v.pair.z) C) frac ∧
      ExteriorBudget P (Gross.region (core v.pair.S v.pair.w) C) frac ∧
      ∀ U δ, v.Fits U δ → ∀ ρ ∈ Icc l δ,
        P (Crossing.exits (C • U) (C*ρ) I) ≤ ENNReal.ofReal (frac/2) *
          P (residents (ball (C • U) (C*ρ)) 0) := by
  obtain ⟨P,B,g⟩ := r.kinetic_sde h k (position j) p
  obtain ⟨a,b⟩ := r.marked_budget h k s j g.toDynamics
  exact ⟨P,B,g,a,b,fun _ _ f _ m => r.sphere_budget h k s pl f m j g.toDynamics⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
