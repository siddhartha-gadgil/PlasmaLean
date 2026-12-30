/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerLinear

/-! # Bounded convergence for continuous and discontinuous marks -/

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

private theorem dom {E : Type} [MeasurableSpace E] {μ : Measure E} {f : ℕ → E → ℝ}
    {g H : E → ℝ} (c : Integrable H μ) (h : ∀ n, Integrable (f n) μ)
    (b : ∀ n z, ‖f n z‖ ≤ H z) (t : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Integrable g μ ∧ Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
  have a := fun n => (h n).aestronglyMeasurable
  have e := ae_of_all μ t
  exact ⟨c.mono' (aestronglyMeasurable_of_tendsto_ae atTop a e)
      (ae_of_all μ fun z => le_of_tendsto (t z).norm (Eventually.of_forall fun n => b n z)),
    tendsto_integral_of_dominated_convergence H a c (fun n => ae_of_all μ (b n)) e⟩

theorem Reads.limit (one : Reads j ξ i σ P (fun _ => 1))
    {f : ℕ → Kinetic.State → ℝ} (a : ∀ n, Reads j ξ i σ P (f n))
    (b : ∀ n s, ‖f n s‖ ≤ 1) (t : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))) :
    Reads j ξ i σ P g := by
  have v (n : ℕ) (z : Kinetic.Book) :
      ‖sum A σ (f n) z‖ ≤ sum A σ (fun _ => 1) z :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => b n _)
  have l (z : Kinetic.Book) :
      Tendsto (fun n => sum A σ (f n) z) atTop (𝓝 (sum A σ g z)) :=
    tendsto_finsetSum _ fun _ _ => t _
  have k (n : ℕ) (z : Incident) :
      ‖weighted j ξ i σ (f n) z‖ ≤ ‖price j ξ i σ z‖ := by
    rw [weighted,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (b _ _)
  have r (z : Incident) :
      Tendsto (fun n => weighted j ξ i σ (f n) z) atTop (𝓝 (weighted j ξ i σ g z)) :=
    (t _).const_mul _
  obtain ⟨il,p⟩ := dom one.left (fun n => (a n).left) v l
  obtain ⟨ir,q⟩ := dom (price_int j ξ i σ).norm (fun n => (a n).right) k r
  exact ⟨il,ir,tendsto_nhds_unique (p.congr' (Eventually.of_forall fun n => (a n).eq)) q⟩

theorem Reads.closed (a : ∀ g, Continuous g → Reads j ξ i σ P g)
    {E : Set Kinetic.State} (e : IsClosed E) :
    Reads j ξ i σ P (E.indicator (fun _ => 1)) := by
  let δ := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have p (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have l : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g := fun (n : ℕ) (s : Kinetic.State) => ((thickenedIndicator (p n) E s : ℝ≥0) : ℝ)
  have c (n : ℕ) : Continuous (g n) := NNReal.continuous_coe.comp
    (thickenedIndicator (p n) E).continuous
  refine Reads.limit (a _ continuous_const) (fun n => a _ (c n)) ?_ ?_
  · intro n s
    rw [Real.norm_of_nonneg (show 0 ≤ g n s from NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (p n) E s
  intro s
  have t := NNReal.tendsto_coe.mpr
    (tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure p l E) s)
  rw [e.closure_eq] at t
  by_cases k : s ∈ E <;> simpa [g,k] using t

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
