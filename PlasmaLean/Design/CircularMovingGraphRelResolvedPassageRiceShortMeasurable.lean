/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortEndpoint

/-! # Integrability of the actual inter-passage count -/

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

namespace Delay

theorem sign_meas (m : MeasurableSet A) (σ : ℝ) (n j : ℕ) :
    MeasurableSet {z | signAt A σ n j z} :=
  (measurableSet_singleton σ).preimage ((side_meas m _).sub (side_meas m _))

theorem follows_meas (m : MeasurableSet A) (σ Δ : ℝ) (n j : ℕ) :
    MeasurableSet {z | follows A σ Δ n j z} := by
  unfold follows
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases q : k ∈ Finset.range (10*(n+1)) ∧
      Kinetic.instant (tick n j) < Kinetic.instant (tick n k) ∧
      Kinetic.instant (tick n k) ≤ Kinetic.instant (tick n (j+1)) + Δ
  · simpa only [q.1,q.2.1,q.2.2,and_true,true_and] using sign_meas m (-σ) n k
  have h : {z | k ∈ Finset.range (10*(n+1)) ∧ signAt A (-σ) n k z ∧
        Kinetic.instant (tick n j) < Kinetic.instant (tick n k) ∧
        Kinetic.instant (tick n k) ≤ Kinetic.instant (tick n (j+1)) + Δ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ u => q ⟨u.1,u.2.2⟩
  exact h.symm ▸ MeasurableSet.empty

theorem grid_meas (m : MeasurableSet A) (σ Δ : ℝ) (n : ℕ) :
    Measurable fun z => ((grid A σ Δ n z).card : ℝ) := by
  have e (z) : ((grid A σ Δ n z).card : ℝ) =
      ∑ j ∈ Finset.range (10*(n+1)), if signAt A σ n j z ∧ follows A σ Δ n j z
        then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [e]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite ((sign_meas m σ n j).inter (follows_meas m σ Δ n j))
      measurable_const measurable_const

end Delay

theorem measurable_quick (m : MeasurableSet A) (h : ∀ᵐ z ∂P, Good A i z)
    (s : |σ| = 1) (Δ : ℝ) :
    AEStronglyMeasurable (fun z => ((quick A σ Δ z).card : ℝ)) P := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Delay.grid_meas m σ Δ n).aestronglyMeasurable) ?_
  filter_upwards [h] with z a
  exact tendsto_const_nhds.congr' ((Delay.exact_count a s Δ).mono
    fun _ e => congrArg Nat.cast e.symm)

/-- The exact delay count is integrable as soon as there is an
integrable majorant, even if the law has an atom at the delay itself. -/
theorem integrable_quick (m : MeasurableSet A) (h : ∀ᵐ z ∂P, Good A i z)
    (s : |σ| = 1) {H : Kinetic.Book → ℝ} (j : Integrable H P)
    (b : ∀ᵐ z ∂P, ((quick A σ Δ z).card : ℝ) ≤ H z) :
    Integrable (fun z => ((quick A σ Δ z).card : ℝ)) P := by
  refine j.mono' (measurable_quick m h s Δ) ?_
  filter_upwards [b] with z f
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact f

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
