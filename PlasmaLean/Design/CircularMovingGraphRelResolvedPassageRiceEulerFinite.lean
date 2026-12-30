/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerGood

/-! # Finiteness and orientation of the actual contact times -/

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
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

theorem Good.isolated (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) :
    ∀ᶠ s in 𝓝 t, s ≠ t → particlePosition z s ∉ frontier A := by
  refine eventually_nhdsWithin_iff.mp
    (show ∀ᶠ s in 𝓝[≠] t, particlePosition z s ∉ frontier A from ?_)
  rcases h.turns t e with a|a <;> exact a.mono fun _ b => b.1

theorem Good.finite (h : Good A i z) : (hits A z).Finite := by
  have c : ContinuousOn (particlePosition z) I := h.cont.snd.fst
  have a : IsCompact (hits A z) := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  by_contra k
  obtain ⟨t,m,v⟩ := Set.Infinite.exists_accPt_of_subset_isCompact k a Subset.rfl
  obtain ⟨s,⟨e,q⟩,w⟩ := ((accPt_iff_frequently.mp v).and_eventually (h.isolated m)).exists
  exact w e q.2

/-- Orientation is intrinsic, with value +1 when the trajectory exits
the core, and −1 when it enters. -/
def orientation (A : Set Space) (z : Kinetic.Book) (t : ℝ) : ℝ :=
  if Out A (particlePosition z) t then 1 else -1

theorem Good.outside (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) :
    (orientation A z t = 1 ∧ Out A (particlePosition z) t) ∨
    (orientation A z t = -1 ∧ Inward A (particlePosition z) t) := by
  unfold orientation
  split
  · exact Or.inl ⟨rfl,by assumption⟩
  exact Or.inr ⟨rfl,(h.turns _ e).resolve_left (by assumption)⟩

theorem Good.endpoints (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) :
    ∀ᶠ s in 𝓝 t,
      (s < t → side A z s = (1+orientation A z t)/2) ∧
      (t < s → side A z s = (1-orientation A z t)/2) := by
  rcases h.outside e with ⟨b,u⟩|⟨b,u⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp u] with s k
    rw [b]
    constructor
    · intro i
      rw [side,indicator_of_mem ((k i.ne).2.mpr i)]
      norm_num
    intro i
    rw [side,indicator_of_notMem (mt (k i.ne').2.mp i.not_gt)]
    norm_num
  filter_upwards [eventually_nhdsWithin_iff.mp u] with s k
  rw [b]
  constructor
  · intro i
    rw [side,indicator_of_notMem (mt (k i.ne).2.mp i.not_gt)]
    norm_num
  intro i
  rw [side,indicator_of_mem ((k i.ne').2.mpr i)]
  norm_num

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
