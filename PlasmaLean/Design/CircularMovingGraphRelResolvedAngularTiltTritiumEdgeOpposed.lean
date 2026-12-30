/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgePatch

/-! # A common cold-edge direction for the tritium and deuterium signals -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Velocity LaunchStress
open Sensor
variable {n p E t₀ : Space} {r η D₀ : ℝ}

/-- The observation direction can be chosen from the reference device.
It works at every dilation, angular strength and positive gate tolerance. -/
structure EdgeDirection (v : Device τ β) (E : Space) : Prop where
  unit : ‖E‖ = 1
  tilt : ∃ p n t : Space, ∃ r > (0:ℝ), Radial v p n ∧ ‖t‖ = 1 ∧
    E = r • (n + (1/4:ℝ) • t) ∧ ∀ u : Traces v, 0 < ⟪E,u.weight p⟫

theorem edge_direction (u : Traces v) : ∃ E, EdgeDirection v E := by
  obtain ⟨p,n,a⟩ := radial_point v
  obtain ⟨t,g,r,h,E,b,k,l⟩ := a.oblique u
  refine ⟨E,k,p,n,t,r,h,a,g,b,?_⟩
  intro y
  have f : p ∈ Set.range (outerFace v).F := u.last.front ▸ a.atEdge
  obtain ⟨q,m⟩ := f
  rw [← m,sheet_value y]
  rw [← m,sheet_value u] at l
  exact l

theorem EdgeDirection.detect (g : EdgeDirection v E)
    (d : BalancedPulse b W S w Λ L F hi rate) (h : 0 < ε) (l : 0 < δ) :
    ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧ U ⊆ Sensor.rim v w Λ δ ∧
      ∀ᵐ z ∂volume.restrict U,
        0 < component d E z ∧ Sensor.direction E (scatter d.profile.data 0 z) < 0 := by
  obtain ⟨p,n,t,r,f,a,m,q,j⟩ := g.tilt
  obtain ⟨η,i,b,k⟩ := plane_gate b d l
  obtain ⟨U,o,w',y⟩ := a.patch d h (j u) i.1 m f q
  have w : U ⊆ Sensor.rim v w Λ δ :=
    fun z e => ⟨(y z e).1.1,(y z e).1.2.le.trans b⟩
  refine ⟨U,o,w',w,?_⟩
  filter_upwards [ae_restrict_mem o.measurableSet,ae_restrict_of_ae k,
    ae_restrict_of_ae (negative_scatter d E)] with z e t g
  obtain ⟨c,s,j⟩ := y z e
  rw [divergence d E z (t (Ioo_subset_Ioc_self c))]
  exact ⟨neg_pos.mpr s,g j⟩

theorem opposed_edge (d : BalancedPulse b W S w Λ L F hi rate) (h : 0 < ε) : Opposed d := by
  obtain ⟨E,g⟩ := edge_direction u
  exact fun _ l => ⟨E,g.unit,g.detect d h l⟩

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
