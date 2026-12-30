/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankCost
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipSign

/-! # The side after the last physical hit in a time interval -/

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

variable {a t u : ℝ}

theorem Good.agree (h : Good A i z) (l : a ∈ I) (r : t ∈ I) (o : a ≤ t)
    (g : ∀ s ∈ Icc a t, s ∉ hits A z) : side A z a = side A z t := by
  let f := particlePosition z
  let U := Icc a t
  have k : U ⊆ I := Icc_subset_Icc l.1 r.2
  have c : ContinuousOn f U := h.cont.snd.fst.mono k
  have away (s : ℝ) (m : s ∈ U) : f s ∉ frontier A := fun x => g s m ⟨k m,x⟩
  have b : f '' U ⊆ _root_.interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t,k,rfl⟩
    by_cases w : f t ∈ closure A
    · exact Or.inl (by_contra fun r => away t k ⟨w,r⟩)
    exact Or.inr w
  have v (s t : ℝ) (r : s ∈ U) (k : t ∈ U) (m : f s ∈ A) : f t ∈ A := by
    by_contra p
    have u : f s ∈ _root_.interior A := by_contra fun w => away s r ⟨subset_closure m,w⟩
    have w : f t ∉ closure A := fun y => away t k ⟨y,fun x => p (interior_subset x)⟩
    obtain ⟨_,_,i,d⟩ := (isPreconnected_Icc.image f c) _ _ isOpen_interior
      isClosed_closure.isOpen_compl b ⟨_,⟨s,r,rfl⟩,u⟩ ⟨_,⟨t,k,rfl⟩,w⟩
    exact d (subset_closure (interior_subset i))
  have p := left_mem_Icc.mpr o
  have q := right_mem_Icc.mpr o
  have m : particlePosition z a ∈ A ↔ particlePosition z t ∈ A :=
    ⟨v _ _ p q,v _ _ q p⟩
  simp only [side,indicator,m]

theorem Good.right_end (h : Good A i z) (r : t ∈ I) (e : u ∈ hits A z)
    (w : u < t) (g : ∀ s ∈ Ioc u t, s ∉ hits A z) :
    side A z t = (1-orientation A z u)/2 := by
  obtain ⟨s,j,b,k⟩ := (((h.endpoints e).filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nhdsWithin.and ((gt_mem_nhds w).filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ s in 𝓝[>] u, s ∈ Ioi u ∧ s ∈ Iio t)).exists
  have l : s ∈ I := ⟨e.1.1.trans (le_of_lt b),(le_of_lt k).trans r.2⟩
  exact (h.agree l r (le_of_lt k) fun _ m =>
    g _ ⟨lt_of_lt_of_le b m.1,m.2⟩).symm.trans (j.2 b)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
