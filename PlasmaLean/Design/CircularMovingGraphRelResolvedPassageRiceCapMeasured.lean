/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapMesh

/-! # Integrability of the censored delay statistic -/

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

/-- Regularity and counts of crossings on a fixed physical region. -/
structure ClockData (P : Measure Kinetic.Book) (A : Set Space) (i : Fin 4) : Prop where
  regular : MeasurableSet A
  good : ∀ᵐ z ∂P, Good A i z
  finite : ∀ σ : ℝ, |σ| = 1 → Integrable (count (times A σ)) P

theorem Law.data {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d}
    (h : Law r A X Q) (i : Fin 4) (m : MeasurableSet A) : ClockData (Q i) A i :=
  ⟨m,h.good i,fun _ s => (h.total_count i s).1⟩

theorem ClockData.late (h : ClockData P A i) (s : |σ| = 1) (Δ : ℝ) :
    Integrable (count (Encounter.late A σ Δ)) P := by
  have a := h.finite σ s
  have b : Integrable (count (quick A σ Δ)) P :=
    integrable_quick h.regular h.good s a (ae_of_all _ fun _ =>
      Nat.cast_le.mpr (Finset.card_le_card (quick_subset _ _ _ _)))
  have c : count (Encounter.late A σ Δ) =
      fun z => count (times A σ) z - count (quick A σ Δ) z := by
    funext z
    simp only [count,Encounter.late,Finset.card_sdiff_of_subset (quick_subset _ _ _ _),
      Nat.cast_sub (Finset.card_le_card (quick_subset _ _ _ _))]
  exact c.symm ▸ a.sub b

theorem ClockData.tail (h : ClockData P A i) (Δ : ℝ) :
    Integrable (tailCount A Δ) P :=
  (h.late (σ:=1) abs_one Δ).add (h.late (σ:=-1) (by simp) Δ)

theorem ClockData.cost (h : ClockData P A i) {d : ℝ} (p : 0 < d) :
    Integrable (Encounter.cost A d) P := by
  have m (n : ℕ) : Integrable (approxCost A d n) P :=
    integrable_finsetSum _ fun _ _ => (h.tail _).mul_const _
  have g : AEStronglyMeasurable (Encounter.cost A d) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (m n).aestronglyMeasurable)
      (h.good.mono fun _ v => v.cost_limit p)
  have u := ((h.finite 1 abs_one).add (h.finite (-1) (by simp))).mul_const d
  apply Integrable.mono' u g
  filter_upwards [h.good] with z w
  have q : 0 ≤ Encounter.cost A d z :=
    Finset.sum_nonneg fun _ _ => (Capped.delay_pos p).le
  rw [Real.norm_of_nonneg q]
  unfold Encounter.cost Capped.total
  refine (Finset.sum_le_sum (g:=fun _ => d) (fun _ _ => Capped.delay_le)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,allTimes,Finset.card_union_of_disjoint w.disjoint_times,
    Nat.cast_add]
  exact le_rfl

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
