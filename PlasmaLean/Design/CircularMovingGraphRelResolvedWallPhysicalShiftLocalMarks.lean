/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalPatch

/-! # Two internal marked surfaces for the fixed-scale prepared pulse -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

open Orbit.Magnetic

variable {ρ : ℝ}

/-- The preimage of a gas patch separated from both launch layers is open
even when the collar used for the preparation is merely a subset. -/
theorem quiet_gas (b : Family J x (Spatial.chargeUnit ε) M 10) (p : 0 < Λ)
    (w : W ⊆ thickening ρ (faces v)) :
    expand (SI.light * Λ) (LaunchStress.quiet v ρ) ⊆ interior (Shift.gas b W Λ) := by
  apply interior_maximal _ ((LaunchStress.quiet_open v ρ).preimage
    (show Continuous (fun z : Space => (SI.light * Λ)⁻¹ • z) by fun_prop))
  intro z e
  have j : (SI.light * Λ)⁻¹ • z ∈ outsideRegion v := v.v.dom.nested e.1
  refine ⟨domain_outer b p j,?_,?_⟩
  · change Λ⁻¹ • SI.light⁻¹ • z ∉ W
    rw [smul_smul,← mul_inv_rev]
    exact fun h => e.2 (thickening_subset_cthickening _ _ (w h))
  change Λ⁻¹ • SI.light⁻¹ • z ∈ outsideRegion v
  rwa [smul_smul,← mul_inv_rev]

/-- The same reference clearance works at each positive physical scale,
independently of the field scale and angular rates. -/
theorem local_marks (v : Device τ β) :
    ∃ ρ > (0 : ℝ), ∀ W ⊆ thickening ρ (faces v),
      ∀ {c ε M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u}
        (b : Family J x (Spatial.chargeUnit ε) M 10) {Λ : ℝ}, 0 < Λ →
        Nonempty (Local (expand (SI.light * Λ) (firstMark v)) (Shift.gas b W Λ)) ∧
        Nonempty (Local (expand (SI.light * Λ) (secondMark v)) (Shift.gas b W Λ)) := by
  have m : IsCompact (firstMark v ∪ secondMark v) :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.union
      v.pair.two.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨ρ,p,j⟩ := LaunchStress.quiet_contains v m (union_subset v.pair.first v.pair.second)
  refine ⟨ρ,p,?_⟩
  intro W w c ε M x u J b Λ q
  have l := mul_pos light_pos q
  have patch {U : Set Space} {B : Space → Space} {k : Collar B}
      (s : Magnetic.Smooth k) (g : Orbit.Geometry k v 1 U)
      (t : closure k.Ω ⊆ LaunchStress.quiet v ρ) (r : Passage.Patch k U) :
      Nonempty (Local (expand (SI.light * Λ) U) (Shift.gas b W Λ)) := by
    have h : r.origin ∈ tsupport r.η := subset_tsupport r.η
      (show r.η r.origin ≠ 0 from r.one.self_of_nhds.trans_ne one_ne_zero)
    exact local_scaled g s r l (quiet_gas b q w ((expand_mem l).mpr (t (r.support h).1)))
  obtain ⟨a,o⟩ := union_subset_iff.mp (j ρ ⟨p,le_rfl⟩)
  obtain ⟨k,s,g,t,⟨r⟩⟩ := Passage.restricted_mark one_pos v.pair.one a
  obtain ⟨k',s',g',t',⟨r'⟩⟩ := Passage.restricted_mark one_pos v.pair.two o
  exact ⟨patch s g t r,patch s' g' t' r'⟩

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
