/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankSide

/-! # A net directed change is paid for by the last excursion -/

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

variable {a t d : ℝ}

theorem Good.cover (h : Good A i z) (l : a ∈ I) (r : t ∈ I) (o : a ≤ t)
    (y : particlePosition z t ∉ frontier A) (j : t-a ≤ d)
    (g : side A z a ≠ side A z t) (p : side A z t = (1-σ)/2) :
    ∃ u ∈ times A σ z, t ∈ Icc u (u + Capped.delay (allTimes A z) d u) := by
  have e : ∃ u ∈ Icc a t, u ∈ hits A z := by
    by_contra! k
    exact g (h.agree l r o k)
  let X := (allTimes A z).filter (· ∈ Icc a t)
  have n : X.Nonempty := e.elim fun u v => ⟨u,Finset.mem_filter.mpr ⟨h.mem_all.mpr v.2,v.1⟩⟩
  let u := X.max' n
  obtain ⟨b,m⟩ := Finset.mem_filter.mp (show u ∈ X from X.max'_mem n)
  have f := h.mem_all.mp b
  have v : u < t := lt_of_le_of_ne m.2 fun s =>
    y (s ▸ (show particlePosition z u ∈ frontier A from f.2))
  have k : ∀ w ∈ Ioc u t, w ∉ hits A z := fun w x q =>
    x.1.not_ge (X.le_max' w (Finset.mem_filter.mpr
      ⟨h.mem_all.mpr q,m.1.trans x.1.le,x.2⟩))
  have i := h.right_end r f v k
  refine ⟨u,h.mem_times.mpr ⟨f,by linarith only [i,p]⟩,m.2,?_⟩
  rcases Capped.mem_options.mp (Capped.delay_mem (F:=allTimes A z) (d:=d) (t:=u)) with
    a|⟨w,c,l,a⟩
  · linarith only [m.1,j,a]
  have b : t < w := lt_of_not_ge fun x => k w ⟨l,x⟩ (h.mem_all.mp c)
  linarith only [b,a]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
