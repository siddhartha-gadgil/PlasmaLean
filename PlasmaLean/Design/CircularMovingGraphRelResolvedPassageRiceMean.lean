/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceResolved
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceAlternations
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSupported

/-! # Mean number of passages per visitor to a marked surface -/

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

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

variable {T : Set Space} {Q : Fin 4 → Measure Book} {L₀ H₀ : ℝ}

/-- The mass-normalized mean of repeated passages, restricted to the histories
which actually visit the surface. The event is measurable in the completion. -/
theorem mean_per_visitor (j : PulseSpecies)
    (k : frontier T ⊆ range X) (b : IsClosed (range X))
    (a : Readings r X T Q L₀ H₀)
    (p : Process D r.system (position j) (Q (position j)))
    {σ : ℝ} (s : |σ| = 1)
    (e : Exact (Q (position j)) (Gross.region T (SI.light*Λ)) σ
      (r.count ((SI.light*Λ) • X) j σ I)) :
    let ℓ := SI.light*Λ
    let E := reaching (range X) ℓ
    let N := (Q (position j)).real E
    let V := referenceRatio x X T j
    let M := Gross.initial T j
    let w := Rapid.reduction (α (position j).castSucc.castSucc)
    let m := ⨍ z in E, (passages (Gross.region T ℓ) σ z).toReal ∂Q (position j)
    NullMeasurableSet E (Q (position j)) ∧ 0 < N ∧
    m = r.count (ℓ • X) j σ I / N ∧
    0 < V/(H₀/M) ∧ 0 < V/(L₀/M) ∧ m ∈ Icc (V/(H₀/M)*w) (V/(L₀/M)*w) := by
  have l := mul_pos light_pos d.length
  obtain ⟨n,u,v,g⟩ := a.directions j
  refine ⟨visitors_meas p b l,n,?_⟩
  rw [setAverage_eq,e.visitors p l k,smul_eq_mul,← div_eq_inv_mul]
  exact ⟨rfl,u,v,g σ s⟩

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
