/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeTori
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockProtected

/-! # An observation region inside the physical wall with vacuum outside the particle support -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

/-- D is an open observation domain in metres and A is a compact
interior set containing the two bulk regions and the moving layers. -/
structure ObservationDomain (v : Device τ β) (W : Set Space) (w Λ : ℝ)
    (A D : Set Space) : Prop where
  regular : Cuts.Regular D
  compact : IsCompact A
  inside : A ⊆ D
  sub : closure D ⊆ Dilation.back (SI.light*Λ) ⁻¹' v.W
  contains : Dilation.back (SI.light*Λ) ⁻¹' core v.v.S v.v.w ⊆ A
  quiet : ∀ x ∉ A, Spatial.back x ∈ shield v W w Λ

theorem observation_domain (v : Device τ β) :
    ∃ e > (0:ℝ), ∀ W ⊆ thickening e (faces v), ∀ w : ℝ, ∀ᶠ Λ in atTop,
      ∃ A D, ObservationDomain v W w Λ A D := by
  obtain ⟨r,p,k⟩ := v.v.dom.co.exists_cthickening_subset_open v.wall.wall.op v.wall.gap
  refine ⟨r/2,half_pos p,?_⟩
  intro W a w
  filter_upwards [eventually_gt_atTop (0:ℝ),LaunchStress.shrink w (half_pos p),
    LaunchStress.shrink 24 (half_pos p)] with Λ g i j
  have l := mul_pos light_pos g
  let E := cthickening r (closure (core v.v.S v.v.w))
  let A := Dilation.back (SI.light*Λ) ⁻¹' E
  have b : IsCompact A := by
    unfold A
    rw [← Dilation.scaled_region l]
    exact v.v.dom.co.cthickening.image (by fun_prop)
  obtain ⟨D,c,n,z⟩ := Cuts.buffered b
    (v.wall.wall.op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop)) (preimage_mono k)
  refine ⟨A,D,c,b,n,z,preimage_mono (subset_closure.trans (self_subset_cthickening _)),
    fun u hu => ?_⟩
  apply shield_far p a g i j
  change Dilation.back Λ (Spatial.back u) ∉ cthickening r (faces v)
  rw [CompleteRun.scale_back]
  exact fun h => hu (cthickening_subset_of_subset r
    (union_subset (frontier_subset_closure.trans (closure_mono v.v.dom.nested))
      frontier_subset_closure) h)

namespace ObservationDomain

theorem live (h : ObservationDomain v W w Λ A D) (p : 0 < Λ) :
    D.Nonempty := by
  obtain ⟨z,hz⟩ := v.inhabited
  refine ⟨(SI.light*Λ) • z,h.inside (h.contains ?_)⟩
  change Dilation.back (SI.light*Λ) ((SI.light*Λ) • z) ∈ core v.v.S v.v.w
  rw [Dilation.back,inv_smul_smul₀ (mul_pos light_pos p).ne']
  exact v.v.dom.nested (v.markers.inside (subset_closure (v.pair.strict.subset hz)))

theorem inner (h : ObservationDomain v W w Λ A D) :
    protectedSI v W w Λ ⊆ D := by
  intro z i
  apply h.inside
  apply h.contains
  change Dilation.back (SI.light*Λ) z ∈ core v.v.S v.v.w
  rw [← CompleteRun.scale_back]
  exact v.v.dom.nested i.1

end ObservationDomain

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
