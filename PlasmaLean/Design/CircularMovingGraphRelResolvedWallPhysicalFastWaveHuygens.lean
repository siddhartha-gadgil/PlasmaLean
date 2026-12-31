/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveProject

/-! # Sharp clearing behind the last launch-current sphere -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

theorem read_zero (o : IsOpen D)
    (R : MaxwellGroup.Fiber →L[ℝ] Space) (Y : MaxwellGroup.State)
    (h : ∀ f : Space → Space, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ D → (∫ x, ⟪R (Y x),f x⟫) = 0) :
    ∀ᵐ x, x ∈ D → R (Y x) = 0 := by
  have g (a : Space) : ∀ᵐ x, x ∈ D → ⟪a,R (Y x)⟫ = 0 := by
    have m : MemLp (fun x => ⟪a,R (Y x)⟫) 2 volume :=
      ((innerSL ℝ a).comp R).comp_memLp Y
    apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((m.locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).locallyIntegrableOn _)
    intro f c k j
    have z := h (fun x => f x • a) (c.smul contDiff_const) k.smul_right
      ((tsupport_smul_subset_left _ _).trans j)
    simpa only [real_inner_smul_right,real_inner_comm (x:=a),smul_eq_mul] using z
  have q := ae_all_iff.mpr (fun i : Fin 3 => g (EuclideanSpace.single i 1))
  filter_upwards [q] with z y i
  ext l
  simpa using y l i

/-- The solenoidal launch need not be spatially compact. Once every
sphere centred in the open detector has passed the support of its curl,
both components of the free wave vanish there. The exceptional null set
may depend on the observation time. -/
theorem huygens (d : Loaded b W S w Λ) (o : IsOpen D)
    (a : Passed (fieldCurl (Traces.physical v w Λ)) D t) (p : 0 ≤ t) :
    ∀ᵐ z, z ∈ D →
      readE (freeState d t z) = 0 ∧ readB (freeState d t z) = 0 := by
  have e := read_zero o readE (freeState d t) (fun _ c k j => (probes d a p c k j).1)
  have q := read_zero o readB (freeState d t) (fun _ c k j => (probes d a p c k j).2)
  filter_upwards [e,q] with z i y h
  exact ⟨i h,y h⟩

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
