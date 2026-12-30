/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortQuick

/-! # The next transverse encounter reverses direction -/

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

theorem Good.alternate (h : Good A i z) {u : ℝ} (l : t ∈ hits A z)
    (d : u ∈ hits A z) (w : t < u) (no : ∀ v ∈ Ioo t u, v ∉ hits A z) :
    orientation A z u = -orientation A z t := by
  let f := particlePosition z
  let U := Ioo t u
  have k : U ⊆ I := Ioo_subset_Icc_self.trans (Icc_subset_Icc l.1.1 d.1.2)
  have c : ContinuousOn f U := h.cont.snd.fst.mono k
  have a (s : ℝ) (m : s ∈ U) : f s ∉ frontier A := fun p => no s m ⟨k m,p⟩
  have b : f '' U ⊆ _root_.interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t,k,rfl⟩
    by_cases w : f t ∈ closure A
    · exact Or.inl (by_contra fun r => a t k ⟨w,r⟩)
    exact Or.inr w
  have v (s t : ℝ) (r : s ∈ U) (k : t ∈ U) (m : f s ∈ A) : f t ∈ A := by
    by_contra p
    have u : f s ∈ _root_.interior A := by_contra fun w => a s r ⟨subset_closure m,w⟩
    have w : f t ∉ closure A := fun y => a t k ⟨y,fun x => p (interior_subset x)⟩
    obtain ⟨_,_,i,d⟩ := (isPreconnected_Ioo.image f c) _ _ isOpen_interior
      isClosed_closure.isOpen_compl b ⟨_,⟨s,r,rfl⟩,u⟩ ⟨_,⟨t,k,rfl⟩,w⟩
    exact d (subset_closure (interior_subset i))
  obtain ⟨s,g,e,j⟩ := (((h.endpoints l).filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nhdsWithin.and ((gt_mem_nhds w).filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ s in 𝓝[>] t, s ∈ Ioi t ∧ s ∈ Iio u)).exists
  obtain ⟨r,p,m,o⟩ := (((h.endpoints d).filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nhdsWithin.and ((lt_mem_nhds w).filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ s in 𝓝[<] u, s ∈ Iio u ∧ s ∈ Ioi t)).exists
  have i : side A z s = side A z r := by
    have b : f s ∈ A ↔ f r ∈ A := ⟨v _ _ ⟨e,j⟩ ⟨o,m⟩,v _ _ ⟨o,m⟩ ⟨e,j⟩⟩
    simp only [side,indicator,show particlePosition z s ∈ A ↔ particlePosition z r ∈ A from b]
  rw [g.2 e,p.1 m] at i
  linarith

/-- The first subsequent hit lies no later than the witnessing return.
In particular two such open time intervals for a given direction do not overlap. -/
theorem Good.next_hit (h : Good A i z) (m : t ∈ quick A σ Δ z) :
    ∃ u ∈ times A (-σ) z, t < u ∧ u ≤ t + Δ ∧ ∀ s ∈ hits A z, t < s → u ≤ s := by
  obtain ⟨l,u,b,g,q⟩ := mem_quick.mp m
  let T := h.finite.toFinset.filter (t < ·)
  have a (s) : s ∈ T ↔ s ∈ hits A z ∧ t < s := by simp [T]
  have p : u ∈ T := (a _).mpr ⟨(h.mem_times.mp b).1,g⟩
  have ne : T.Nonempty := ⟨_,p⟩
  have j := (a _).mp (T.min'_mem ne)
  have i (s) (k : s ∈ hits A z) (w : t < s) := T.min'_le s ((a _).mpr ⟨k,w⟩)
  refine ⟨_,h.mem_times.mpr ⟨j.1,?_⟩,j.2,(T.min'_le u p).trans q,i⟩
  rw [← (h.mem_times.mp l).2]
  exact h.alternate (h.mem_times.mp l).1 j.1 j.2 fun s x y => x.2.not_ge (i _ y x.1)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
