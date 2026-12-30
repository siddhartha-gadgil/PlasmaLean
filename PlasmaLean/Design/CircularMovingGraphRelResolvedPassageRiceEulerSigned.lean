/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMean

/-! # Comparison of a signed kinetic reading with a one-way marked count -/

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

namespace Tally
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

variable {δ : ℝ}

theorem signed_le (A : Set Space) (σ : ℝ) (g : Kinetic.State → ℝ)
    (z : Kinetic.Book) (n : ℕ)
    (k : ∀ t ∈ I, 0 ≤ U.1 (travel z t) ∧ U.1 (travel z t) ≤ g (travel z t) + δ) :
    tested σ (side A z) (fun t => U.1 (travel z t)) n ≤
      grid A σ g n z + δ * changes σ (side A z) n := by
  rw [tested,grid,reading,changes,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := k _ (tick n (j+1)).property
  apply le_trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) h.1)
  rw [mass,mul_comm δ,← mul_add]
  exact mul_le_mul_of_nonneg_left h.2 mass_nonneg

theorem Budget.signed_step (a : Budget A σ P) (d : Cuts.Regular D) (p : Process D Y i P)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1)
    (m : U ∈ tests Y i) (j : admissible D Y i U)
    (e : 0 ≤ δ) (l : ∀ s ∈ chamber D Y i 0 10, U.1 s ≤ g s + δ) (n : ℕ) :
    -σ * (∫ z, bill U (side A) (held A n) z ∂P) ≤
      (∫ z, grid A σ g n z ∂P) + δ * ∫ z, total A σ z ∂P := by
  obtain ⟨b,b₀⟩ := centered_eq a.measurable p m n
  have h : Integrable (bill U (side A) (held A n)) P := bill_integrable d p m j (side_weight a.measurable) (prior_weight a.measurable n)
  have t : -σ * (∫ z, bill U (side A) (held A n) z ∂P) =
      ∫ z, σ * (centered A U n z - bill U (side A) (held A n) z) ∂P := by
    rw [integral_const_mul,integral_sub b h,b₀]
    ring
  rw [t,← integral_const_mul,← integral_add (a.grid_int p c k n) (a.total_int.const_mul δ)]
  apply integral_mono_ae ((b.sub h).const_mul σ) ((a.grid_int p c k n).add
    (a.total_int.const_mul δ))
  obtain ⟨_,s,q⟩ := Maximal.regularity d m
  filter_upwards [p.histories,(p.equation U m).2,(p.integrable _ s q).1,a.bounded]
    with z w v r x
  change σ * (centered A U n z - bill U (side A) (held A n) z) ≤
    grid A σ g n z + δ * total A σ z
  refine le_trans (le_of_eq ?_) ((signed_le (U:=U) A σ g z n
    (fun t b => ⟨(j _ (w.2.2.2.2.2.1 t b)).1,l _ (w.2.2.2.2.2.1 t b)⟩)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (x n) e)))
  rw [by_parts,decomposition a.measurable n v.1 r,bill]
  ring

theorem Budget.signed (a : Budget A σ P) (d : Cuts.Regular D) (r : Cuts.Regular A)
    (p : Process D Y i P) (c : Continuous g)
    (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1)
    (m : U ∈ tests Y i) (j : admissible D Y i U)
    (e : 0 ≤ δ) (l : ∀ s ∈ chamber D Y i 0 10, U.1 s ≤ g s + δ) :
    -σ * (∫ z, bill U (side A) (side A) z ∂P) ≤
      (∫ z, marked A σ g z ∂P) + δ * ∫ z, total A σ z ∂P :=
  le_of_tendsto_of_tendsto
    (((held_limit d r p a.measurable m j).const_mul (-σ)).comp mesh_top)
    ((a.mean_limit p c k).add_const _)
    (Eventually.of_forall fun n => a.signed_step d p c k m j e l (mesh n))

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
