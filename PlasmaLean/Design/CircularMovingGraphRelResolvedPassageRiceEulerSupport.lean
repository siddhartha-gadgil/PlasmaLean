/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerBorel

/-! # Strict one-sided momentum and positive phase density at every crossing -/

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

/-- The image of the strictly positive part of the kinetic flux. -/
def populated (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ) :=
  Chart.mark X '' ((block ξ i ×ˢ angularCell) ∩ {z | 0 < price j ξ i σ z})

theorem populated_meas (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ : ℝ) :
    MeasurableSet (populated j ξ i σ) := by
  let K := block ξ i ×ˢ angularCell
  have a : IsCompact K := (block_compact ξ i).prod (isCompact_Icc.prod isCompact_Icc)
  let M (n : ℕ) := K ∩ {z | Tally.error n ≤ price j ξ i σ z}
  have e : populated j ξ i σ = ⋃ n, Chart.mark X '' M n := by
    ext s
    constructor
    · rintro ⟨z,⟨b,h⟩,rfl⟩
      have p : 0 < price j ξ i σ z := h
      obtain ⟨n,q⟩ := (Tally.error_limit.eventually (gt_mem_nhds p)).exists
      exact Set.mem_iUnion.mpr ⟨n,z,⟨b,q.le⟩,rfl⟩
    intro h
    obtain ⟨n,z,⟨b,k⟩,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨z,⟨b,(Tally.error_pos n).trans_le k⟩,rfl⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ =>
    ((a.inter_right (isClosed_le continuous_const (price_cont j ξ i σ))).image
      j.mark_cont).measurableSet

theorem Formula.positive (f : Formula j ξ i σ P) :
    ∀ᵐ z ∂P, ∀ t ∈ times A σ z,
      0 < Gross.density ξ i ((travel z t).1,particleMomentum z t) ∧
      ∃ q ∈ angularCell, X q = particlePosition z t ∧
        0 < ‖Gross.normal X q‖ ∧
        0 < -σ * ⟪particleVelocity i z t,j.N q⟫ := by
  have k := f.avoid (populated_meas j ξ i σ).compl
    (fun z a h => not_not.mpr ⟨z,⟨a,h⟩,rfl⟩)
  filter_upwards [k] with z h
  intro t m
  have u : travel z t ∈ populated j ξ i σ := by_contra (h t m)
  obtain ⟨⟨⟨s,p⟩,q⟩,⟨b,c⟩,e⟩ := u
  have e₁ : s = (travel z t).1 := congrArg Prod.fst e
  have e₂ : X q = particlePosition z t := congrArg (fun x : Kinetic.State => x.2.1) e
  have e₃ : p = particleMomentum z t := congrArg (fun x : Kinetic.State => x.2.2) e

  let V := -σ * ⟪SI.speed i p,j.N q⟫
  change 0 < Gross.density ξ i (s,p) * ‖Gross.normal X q‖ * max V 0 at c
  have n := Gross.density_nonneg ξ i (t:=s) b.1.2.1 p
  have w : 0 < Gross.density ξ i (s,p) * ‖Gross.normal X q‖ :=
    pos_of_mul_pos_left c (le_max_right _ _)
  have a : 0 < max V 0 := pos_of_mul_pos_right c w.le
  have l : 0 < V := lt_of_not_ge fun v => a.not_ge (max_le v le_rfl)
  refine ⟨?_,q,b.2,e₂,pos_of_mul_pos_right w n,?_⟩
  · rw [← e₁,← e₃]
    exact pos_of_mul_pos_left w (norm_nonneg _)
  rw [particleVelocity,← e₃]
  exact l

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
