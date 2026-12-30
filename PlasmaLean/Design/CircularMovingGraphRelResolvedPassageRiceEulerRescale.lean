/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerTurns

/-! # Scaling the transverse crossing criterion to physical space -/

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

theorem Turns.scale (a : Turns A) (p : 0 < ℓ) : Turns (Gross.region A ℓ) := by
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero ℓ p.ne'
  have e : Gross.region A ℓ = H '' A := rfl
  rw [e]
  intro f v t h k z
  have m (x : Space) (B : Set Space) : x ∈ H '' B ↔ H.symm x ∈ B := by
    constructor
    · rintro ⟨y,i,rfl⟩
      rwa [H.symm_apply_apply]
    exact fun q => ⟨_,q,H.apply_symm_apply x⟩
  have r : HasDerivAt (H.symm ∘ f) (ℓ⁻¹ • v) t := h.const_smul ℓ⁻¹
  have b : H.symm (f t) ∈ frontier A := by
    rw [← H.image_frontier,m] at k
    exact k
  have c : ¬ Tangent A t ((H.symm ∘ f) t) (ℓ⁻¹ • v) := by
    rintro ⟨g,d,w,u⟩
    apply z
    refine ⟨ℓ • g,?_,?_,?_⟩
    · rw [Pi.smul_apply,d]
      exact H.apply_symm_apply _
    · have w := w.const_smul ℓ
      rwa [smul_inv_smul₀ p.ne'] at w
    filter_upwards [u] with s i
    rw [← H.image_frontier]
    exact mem_image_of_mem H i
  rcases a r b c with j|j
  · left
    filter_upwards [j] with s i
    rw [← H.image_frontier,m,m]
    exact i
  right
  filter_upwards [j] with s i
  rw [← H.image_frontier,m,m]
  exact i

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
