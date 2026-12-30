/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerClass

/-! # Borel events in full phase space -/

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
variable {k : Preparation} {P : Measure Kinetic.Book} {g u₀ : Kinetic.State → ℝ}
  {j : Chart A X} {ξ : Zone k c 1}

/-- Finite partial sums of disjoint indicators never exceed one and
stabilize pointwise. -/
private theorem indicator_partial {f : ℕ → Set Kinetic.State}
    (b : Pairwise (fun m n => Disjoint (f m) (f n))) (s : Kinetic.State) :
    let G := fun n => ∑ r ∈ Finset.range n, (f r).indicator (fun _ => (1:ℝ)) s
    (∀ n, ‖G n‖ ≤ 1) ∧ Tendsto G atTop (𝓝 ((⋃ n, f n).indicator (fun _ => 1) s)) := by
  intro G
  by_cases h : s ∈ ⋃ n, f n
  · obtain ⟨r,p⟩ := Set.mem_iUnion.mp h
    have a (m) (l : m ≠ r) : s ∉ f m := fun k => Set.disjoint_left.mp (b l) k p
    have e (n) : G n = if r < n then 1 else 0 := by
      split
      next h =>
        rw [show G n = _ from Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr h)
          (f:=fun m => (f m).indicator (fun _ => (1:ℝ)) s)
          (fun m _ k => indicator_of_notMem (a m k) _),indicator_of_mem p]
      next h =>
        exact Finset.sum_eq_zero fun m i =>
          indicator_of_notMem (a m (ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp i)
            (le_of_not_gt h)))) _
    constructor
    · intro n
      rw [e]
      split <;> simp
    rw [indicator_of_mem (Set.mem_iUnion.mpr ⟨r,p⟩)]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop r).mono fun n m => by simp [e n,m])
  have p (r : ℕ) : s ∉ f r := fun v => h (Set.mem_iUnion.mpr ⟨_,v⟩)
  simp [G,h,p]

theorem Reads.event (a : ∀ g, Continuous g → Reads j ξ i σ P g)
    {E : Set Kinetic.State} (e : MeasurableSet E) :
    Reads j ξ i σ P (E.indicator (fun _ => 1)) := by
  have one := a (fun _ => 1) continuous_const
  have l (S : Set Kinetic.State) (k : Reads j ξ i σ P (S.indicator (fun _ => 1))) :
      Reads j ξ i σ P (Sᶜ.indicator (fun _ => 1)) := by
    rw [Set.indicator_compl]
    exact one.sub k
  induction E,e using MeasurableSet.induction_on_open with
  | isOpen E o =>
    simpa only [compl_compl] using l Eᶜ (Reads.closed a o.isClosed_compl)
  | compl S _ k => exact l S k
  | iUnion f b _ k =>
    let G := fun (n : ℕ) (s : Kinetic.State) =>
      ∑ m ∈ Finset.range n, (f m).indicator (fun _ => (1:ℝ)) s
    have p (n : ℕ) : Reads j ξ i σ P (G n) := by
      induction n with
      | zero => exact a _ (by simp [G]; exact continuous_const)
      | succ n ih =>
        rw [show G (n+1) = G n + (f n).indicator (fun _ => 1) by
          funext s; simp [G,Finset.sum_range_succ] ]
        exact ih.add (k n)
    exact Reads.limit one p (fun n s => (indicator_partial b s).1 n)
      (fun s => (indicator_partial b s).2)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
