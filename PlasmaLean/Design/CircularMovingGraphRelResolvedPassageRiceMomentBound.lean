/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentSamples

/-! # An integrable counting majorant for every subdivision -/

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


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

namespace Moment

theorem samples_bound (A : Set Space) (σ p : ℝ) (n : ℕ) (z : Kinetic.Book) :
    ‖samples A σ p n z‖ ≤ count (times A σ) z * (10:ℝ)^p := by
  by_cases e : n = 0
  · simp only [samples,mesh,e,Finset.range_zero,Finset.sum_empty,norm_zero,count]
    positivity
  let u := (10:ℝ)^p/n
  have q : 0 ≤ u := by unfold u; positivity
  rw [Real.norm_of_nonneg (show 0 ≤ samples A σ p n z by
      unfold samples mesh count; exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) q)]
  unfold samples mesh
  refine le_trans (Finset.sum_le_sum (g:=fun _ => count (times A σ) z*u)
    (fun _ _ => mul_le_mul_of_nonneg_right ?_ q)) ?_
  · exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold u
  have r : (n:ℝ) ≠ 0 := by exact_mod_cast e
  exact le_of_eq (by field_simp)

theorem paid (h : ClockData P A i) (s : |σ| = 1) (n : ℕ) :
    Integrable (samples A σ p n) P ∧
    (∫ z, samples A σ p n z ∂P) =
      mesh (fun u => dirLag P A σ (u ^ p⁻¹)) ((10:ℝ)^p) n := by
  let u := (10:ℝ)^p/n
  let f := fun j : ℕ => fun z => count (late A σ ((j*u)^p⁻¹)) z * u
  have k : ∀ j ∈ Finset.range n, Integrable (f j) P :=
    fun j _ => (h.late s _).mul_const _
  refine ⟨integrable_finsetSum _ k,(integral_finsetSum _ k).trans ?_⟩
  simp only [f,integral_mul_const,mesh,dirLag]
  rfl

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
