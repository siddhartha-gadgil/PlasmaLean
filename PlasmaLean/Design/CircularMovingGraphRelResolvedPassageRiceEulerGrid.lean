/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMatch

/-! # A finite reindexing of the sampled passages by actual crossing times -/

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

theorem Good.empty_cell (h : Good A i z) (n j : ℕ) (l : j < 10*(n+1))
    (q : j ∉ h.finite.toFinset.image (bin n)) :
    side A z (Kinetic.instant (tick n j)) = side A z (Kinetic.instant (tick n (j+1))) := by
  let f := particlePosition z
  let U := Tally.step n j
  have c : ContinuousOn f U := h.cont.snd.fst.mono (Tally.sub_interval l)
  have a (t : ℝ) (m : t ∈ U) : f t ∉ frontier A := by
    intro u
    have e : Kinetic.instant (tick n j) ≠ t := by
      intro r
      exact h.off _ (r.symm ▸ (show particlePosition z t ∈ frontier A from u))
    exact q (Finset.mem_image.mpr ⟨t,h.finite.mem_toFinset.mpr ⟨Tally.sub_interval l m,u⟩,
      bin_correct l ⟨lt_of_le_of_ne m.1 e,m.2⟩⟩)
  have b : f '' U ⊆ _root_.interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t,k,rfl⟩
    by_cases w : f t ∈ closure A
    · exact Or.inl (by_contra fun r => a t k ⟨w,r⟩)
    exact Or.inr w
  have v (s t : ℝ) (r : s ∈ U) (k : t ∈ U) (m : f s ∈ A) : f t ∈ A := by
    by_contra p
    have u : f s ∈ _root_.interior A := by_contra fun w => a s r ⟨subset_closure m,w⟩
    have w : f t ∉ closure A := fun y => a t k ⟨y,fun x => p (interior_subset x)⟩
    obtain ⟨_,_,i,d⟩ := (isPreconnected_Icc.image f c) _ _ isOpen_interior
      isClosed_closure.isOpen_compl b ⟨_,⟨s,r,rfl⟩,u⟩ ⟨_,⟨t,k,rfl⟩,w⟩
    exact d (subset_closure (interior_subset i))
  have p := left_mem_Icc.mpr (Tally.order l)
  have r := right_mem_Icc.mpr (Tally.order l)
  by_cases g : f (Kinetic.instant (tick n j)) ∈ A
  · rw [side,side,indicator_of_mem g,indicator_of_mem (v _ _ p r g)]
  rw [side,side,indicator_of_notMem g,indicator_of_notMem (mt (v _ _ r p) g)]

/-- For sufficiently fine grids, every sign change corresponds to one
and only one physical encounter. -/
theorem Good.grid_sum (h : Good A i z) (s : |σ| = 1) :
    ∀ᶠ n in atTop, ∀ g : Kinetic.State → ℝ,
      Tally.grid A σ g n z = ∑ t ∈ h.finite.toFinset,
        if orientation A z t = σ then g (travel z (after n t)) else 0 := by
  filter_upwards [h.inject,h.recognize_all σ s] with n a b
  intro g
  let f := fun j => Tally.mass σ (side A z) n j * g (travel z (Kinetic.instant (tick n (j+1))))
  have k : h.finite.toFinset.image (bin n) ⊆ Finset.range (10*(n+1)) := by
    intro j w
    obtain ⟨t,i,rfl⟩ := Finset.mem_image.mp w
    exact Finset.mem_range.mpr (h.bin_lt (h.finite.mem_toFinset.mp i) n)
  have e (j) (u : j ∈ Finset.range (10*(n+1))) (v : j ∉ h.finite.toFinset.image (bin n)) :
      f j = 0 := by
    simp [f,Tally.mass,h.empty_cell n j (Finset.mem_range.mp u) v]
  change (∑ j ∈ Finset.range (10*(n+1)), f j) = _
  rw [← Finset.sum_subset k e,Finset.sum_image (by rwa [h.finite.coe_toFinset])]
  apply Finset.sum_congr rfl
  intro t i
  dsimp only [f]
  rw [b t (h.finite.mem_toFinset.mp i)]
  split <;> simp [after]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
